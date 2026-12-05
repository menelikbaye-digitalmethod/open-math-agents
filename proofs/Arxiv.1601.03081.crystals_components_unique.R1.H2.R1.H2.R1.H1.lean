import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1
import Mathlib

/-! Assembly proof of Arxiv.1601.03081.crystals_components_unique.R1.H2.R1.H2.R1.H1 combining reduction R1 and proved hypotheses H1, H2. -/


/- The two normalized crystal quotients give finite divisor certificates for
fixed reduced components. Kernel certificates exclude every odd second
reduced component through 31. Above that range, the second quotient is
at least four. Its value four gives consecutive shifted squares and
larger values are governed by the nondegenerate quadratic recurrence. -/

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1

theorem largeComponent_dvd (a b : ℕ)
    (h : (a+1)*(b+1) ∣ (a+b)^2) : (b : ℤ)+1 ∣ ((a : ℤ)-1)^2 := by
  have hs : b+1 ∣ (a+b)^2 := (dvd_mul_left (b+1) (a+1)).trans h
  have hs' : (b : ℤ)+1 ∣ ((a : ℤ)+b)^2 := by exact_mod_cast hs
  have hrewrite : ((a : ℤ)-1)^2 =
      ((a : ℤ)+b)^2 - ((b : ℤ)+1)*(2*(a : ℤ)+b-1) := by ring
  rw [hrewrite]
  exact dvd_sub hs' (dvd_mul_right _ _)

theorem normalized_bounds {g x y z : ℕ}
    (hg : 1 < g) (hx : 0 < x) (horder : g*y ≤ x*z)
    (hdiv : (g*x+1)*(y*z+1) ∣ (g*x+y*z)^2) :
    y*z ≤ g*x*(g*x-2) ∧ y^2 ≤ x^2*(g*x-2) := by
  have hgx : 2 ≤ g*x := by
    have := Nat.mul_le_mul_left g (show 1 ≤ x by omega)
    omega
  obtain ⟨k,hk⟩ := largeComponent_dvd (g*x) (y*z) hdiv
  push_cast at hk
  have hdpos : (0 : ℤ) < (y : ℤ)*z+1 := by positivity
  have hnpos : (0 : ℤ) < (((g : ℤ)*x)-1)^2 := by
    have hgx' : (2 : ℤ) ≤ (g : ℤ)*x := by exact_mod_cast hgx
    exact pow_pos (by omega) _
  have hkpos : 0 < k := by
    by_contra he
    have hm := mul_nonpos_of_nonneg_of_nonpos hdpos.le (le_of_not_gt he)
    rw [← hk] at hm
    exact hnpos.not_ge hm
  have hle : (y : ℤ)*z+1 ≤ (((g : ℤ)*x)-1)^2 := by
    rw [hk]
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ k by omega) hdpos.le)
  have hu : y*z ≤ g*x*(g*x-2) := by
    have hcast : ((g*x-2 : ℕ) : ℤ) = (g : ℤ)*x-2 := by
      rw [Nat.cast_sub hgx]
      push_cast
      rfl
    exact_mod_cast (show (y : ℤ)*z ≤ ((g : ℤ)*x)*((g*x-2 : ℕ) : ℤ) by
      rw [hcast]
      linarith only [hle,
        show ((g : ℤ)*x-1)^2-1 = ((g : ℤ)*x)*((g : ℤ)*x-2) by ring])
  refine ⟨hu, ?_⟩
  have ht : g*y^2 ≤ g*(x^2*(g*x-2)) := by
    calc
      g*y^2 = (g*y)*y := by ring
      _ ≤ (x*z)*y := Nat.mul_le_mul_right y horder
      _ = x*(y*z) := by ring
      _ ≤ x*(g*x*(g*x-2)) := Nat.mul_le_mul_left x hu
      _ = g*(x^2*(g*x-2)) := by ring
  exact Nat.le_of_mul_le_mul_left ht (by omega)

theorem one_component_bounds {g y z : ℕ}
    (hg : 1 < g) (horder : g*y ≤ z)
    (hdiv : (g+1)*(y*z+1) ∣ (g+y*z)^2) :
    y*z ≤ g*(g-2) ∧ y^2+2 ≤ g := by
  obtain ⟨hz,hy⟩ := normalized_bounds hg (show 0 < 1 by decide)
    (by simpa using horder) (by simpa using hdiv)
  simp at hz hy
  exact ⟨hz, by omega⟩

theorem difference_bounds {g x y z r s : ℤ} (hg : 2 ≤ g)
    (hx : 1 ≤ x) (hxy : x < y) (ho : g*y ≤ x*z)
    (hr : 0 < r)
    (hp : (y*z+1)*r = (g*x-1)^2)
    (hq : (x*z+1)*s = (g*y-1)^2) :
    0 < x^3*s-y^3*r ∧ x^3*s-y^3*r < 2*x^2*(y-x) := by
  have hy : 1 ≤ y := by omega
  have hgz : 0 < g*y := by positivity
  have hz : 0 < z := by
    by_contra! hn
    exact hgz.not_ge (ho.trans (mul_nonpos_of_nonneg_of_nonpos (by omega) hn))
  have hrBound : y^2*r < g*x^3 := by
    have h₁ : (g*y)*y*r ≤ (x*z)*y*r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ho (by omega)) hr.le
    have h₂ : ((x : ℤ)*(g*x-1)^2) < g*(g*x^3) := by
      have hgx : 2 ≤ g*x := by nlinarith [mul_nonneg (show 0 ≤ g-2 by omega) (show 0 ≤ x-1 by omega)]
      have hsq : (g*x-1)^2 < (g*x)^2 := by nlinarith only [hgx]
      calc
        x*(g*x-1)^2 < x*(g*x)^2 := mul_lt_mul_of_pos_left hsq (by omega)
        _ = g*(g*x^3) := by ring
    have h₃ : (x*z)*y*r ≤ x*(g*x-1)^2 := by
      calc
        (x*z)*y*r = x*(y*z*r) := by ring
        _ ≤ x*((y*z+1)*r) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [hr]) (by omega)
        _ = x*(g*x-1)^2 := by rw [hp]
    have hm : g*(y^2*r) < g*(g*x^3) := by
      calc
        g*(y^2*r) = (g*y)*y*r := by ring
        _ ≤ (x*z)*y*r := h₁
        _ ≤ x*(g*x-1)^2 := h₃
        _ < g*(g*x^3) := h₂
    exact lt_of_mul_lt_mul_left hm (by omega)
  have id : (x*z+1)*(x^3*s-y^3*r) =
      (y-x)*(2*g*x^2*y-x^2-x*y-y^2*r) := by
    linear_combination x^3*hq-y^2*x*hp
  have hCore : 0 < 2*g*x^2*y-x^2-x*y-y^2*r := by
    have hMid : x^2+x*y ≤ g*x^2*y := by
      have hxx : x ≤ x*x := by nlinarith [mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ x-1 by omega)]
      have hyy : x ≤ y := by omega
      have h₁ := mul_le_mul_of_nonneg_left hyy (show 0 ≤ x by omega)
      have h₂ := mul_le_mul_of_nonneg_right hxx (show 0 ≤ y by omega)
      have h₃ : 2*(x*x*y) ≤ g*(x*x*y) :=
        mul_le_mul_of_nonneg_right hg (by positivity)
      nlinarith only [h₁,h₂,h₃]
    have hBig : g*x^3 ≤ g*x^2*y :=
      (show g*x^3 = (g*x^2)*x by ring) ▸
        mul_le_mul_of_nonneg_left hxy.le (by positivity)
    linarith only [hrBound, hMid, hBig]
  have hden : 0 < x*z+1 := by positivity
  constructor
  · by_contra! hn
    have hnon := mul_nonpos_of_nonneg_of_nonpos hden.le hn
    rw [id] at hnon
    exact (mul_pos (sub_pos.mpr hxy) hCore).not_ge hnon
  · have hLower : g*y < x*z+1 := by omega
    have hSmall : 2*g*x^2*y-x^2-x*y-y^2*r < 2*x^2*(x*z+1) := by
      have h₁ := mul_lt_mul_of_pos_left hLower (show 0 < 2*x^2 by positivity)
      have h₂ : 0 < x^2+x*y+y^2*r := by positivity
      nlinarith only [h₁,h₂]
    have hProduct :
        (x*z+1)*(x^3*s-y^3*r) < (x*z+1)*(2*x^2*(y-x)) := by
      rw [id]
      calc
        (y-x)*(2*g*x^2*y-x^2-x*y-y^2*r) < (y-x)*(2*x^2*(x*z+1)) :=
          mul_lt_mul_of_pos_left hSmall (sub_pos.mpr hxy)
        _ = (x*z+1)*(2*x^2*(y-x)) := by ring
    exact lt_of_mul_lt_mul_left hProduct hden.le

theorem partner_congruence {a b q r : ℤ} (hb : b+1 ≠ 0)
    (hq : (a+b)^2 = (a+1)*(b+1)*q)
    (hr : (b+1)*r = (a-1)^2) :
    a+1 ∣ r+b-3 := by
  refine ⟨q-2, ?_⟩
  apply mul_left_cancel₀ hb
  linear_combination hr+hq

theorem shifted_square_dvd {a b q : ℤ}
    (hq : (a+b)^2 = (a+1)*(b+1)*q) :
    a+1 ∣ (b-1)^2 := by
  refine ⟨(b+1)*q-(a+2*b-1), ?_⟩
  linear_combination hq

theorem component_dvd_square {g x y z r s p : ℤ}
    (hz : y*z+1 ≠ 0)
    (hp : (y*z+1)*r = (g*x-1)^2)
    (hq : (x*z+1)*s = (g*y-1)^2)
    (hquot : (g*x+y*z)^2 = (g*x+1)*(y*z+1)*p) :
    let d := x^3*s-y^3*r
    g*x+1 ∣ ((x+y)*(d+(y-x)*y*(x+2*y)))^2 := by
  let A := g*x+1
  let d := x^3*s-y^3*r
  let C := (x+y)*(d+(y-x)*y*(x+2*y))
  let u := y*z-1
  let K := x*d-(y-x)*y^3
  change A ∣ C^2
  have hu : A ∣ u^2 := shifted_square_dvd hquot
  have hr : A ∣ r+u-2 := by
    rw [show r+u-2 = r+y*z-3 by dsimp [u]; ring]
    exact partner_congruence hz hquot hp
  have hd : (x*z+1)*d = (y-x)*(2*g*x^2*y-x^2-x*y-y^2*r) := by
    dsimp [d]
    linear_combination x^3*hq-y^2*x*hp
  have hE : A ∣ d*(x*u+x+y)+(y-x)*y*(x^2+3*x*y+y^2*r) :=
    ⟨2*x*y^2*(y-x), by
      dsimp [A,u]
      linear_combination y*hd⟩
  have hLin : A ∣ C+K*u := by
    rw [show C+K*u =
        d*(x*u+x+y)+(y-x)*y*(x^2+3*x*y+y^2*r)-
          ((y-x)*y^3)*(r+u-2) by dsimp [C,K]; ring]
    exact dvd_sub hE (dvd_mul_of_dvd_right hr ((y-x)*y^3))
  rw [show C^2 = (C+K*u)*(C-K*u)+K^2*u^2 by ring]
  exact dvd_add (dvd_mul_of_dvd_left hLin (C-K*u))
    (dvd_mul_of_dvd_right hu (K^2))

theorem dual_divisor_bounds {g x y z r s p q : ℤ}
    (hxz : x*z+1 ≠ 0) (hyz : y*z+1 ≠ 0)
    (hr : (y*z+1)*r = (g*x-1)^2)
    (hs : (x*z+1)*s = (g*y-1)^2)
    (hp : (g*x+y*z)^2 = (g*x+1)*(y*z+1)*p)
    (hq : (g*y+x*z)^2 = (g*y+1)*(x*z+1)*q) :
    let d := x^3*s-y^3*r
    (g*x+1 ∣ ((x+y)*(d+(y-x)*y*(x+2*y)))^2) ∧
      (g*y+1 ∣ ((x+y)*(d+(y-x)*x*(y+2*x)))^2) := by
  dsimp only
  refine ⟨component_dvd_square hyz hr hs hp, ?_⟩
  have he :
      ((x+y)*(x^3*s-y^3*r+(y-x)*x*(y+2*x)))^2 =
      ((y+x)*(y^3*r-x^3*s+(x-y)*x*(y+2*x)))^2 := by ring
  rw [he]
  exact component_dvd_square hxz hs hr hq

theorem even_partner (a b : ℕ) (ha : Odd a) (hb : Odd b)
    (hd : (a+1)*(b+1) ∣ (a+b)^2)
    {r : ℤ} (hr : ((b : ℤ)+1)*r = ((a : ℤ)-1)^2) : ∃ j : ℤ, r = 2*j := by
  obtain ⟨q,hq⟩ := hd
  have hq' : ((a : ℤ)+b)^2 = (a+1)*(b+1)*q := by exact_mod_cast hq
  have hV : r = ((q : ℤ)-2)*(a+1)+4-(b+1) := by
    apply mul_left_cancel₀ (show ((b : ℤ)+1) ≠ 0 by positivity)
    linear_combination hr+hq'
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  have hu' : (a : ℤ) = 2*(u : ℤ)+1 := by exact_mod_cast hu
  have hv' : (b : ℤ) = 2*(v : ℤ)+1 := by exact_mod_cast hv
  refine ⟨((q : ℤ)-2)*(u+1)+2-(v+1), ?_⟩
  rw [hV, hu', hv']
  ring

theorem consecutive_squares {c b : ℕ} (hc : Odd c) (hb : Odd b)
    (hcb : c ≤ b) (h : (c+b)^2 = 4*((c+1)*(b+1))) :
    ∃ t : ℕ, c+1 = 2*t^2 ∧ b+1 = 2*(t+1)^2 := by
  obtain ⟨u, hu⟩ := hc
  obtain ⟨v, hv⟩ := hb
  have huv : u ≤ v := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le huv
  have hdif : b = c + 2*d := by omega
  have h' : ((c : ℤ)+(b : ℤ))^2 = 4*(((c : ℤ)+1)*(b+1)) := by exact_mod_cast h
  have hdif' : (b : ℤ) = (c : ℤ) + 2*d := by exact_mod_cast hdif
  have hd2' : (d : ℤ)^2 = (c : ℤ)+b+1 := by
    rw [hdif'] at h' ⊢
    nlinarith only [h']
  have hd2 : d^2 = c+b+1 := by exact_mod_cast hd2'
  have hodd : Odd (d^2) := by
    rw [hd2]
    exact ⟨u+v+1, by omega⟩
  have hoddd : Odd d := Nat.Odd.of_mul_left (by simpa only [pow_two] using hodd)
  obtain ⟨t, ht⟩ := hoddd
  have ht' : (d : ℤ) = 2*(t : ℤ)+1 := by exact_mod_cast ht
  refine ⟨t, ?_, ?_⟩
  · exact_mod_cast (show (c : ℤ)+1 = 2*(t : ℤ)^2 by
      rw [ht', hdif', ht'] at hd2'
      nlinarith only [hd2'])
  · exact_mod_cast (show (b : ℤ)+1 = 2*((t : ℤ)+1)^2 by
      rw [ht', hdif', ht'] at hd2'
      nlinarith only [hd2', hdif', ht'])

theorem prime_mod_eight_of_twice_square {p n t : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpd : p ∣ n) (ht : n+1 = 2*t^2) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : (n : ZMod p) = 0 := by
    obtain ⟨k,rfl⟩ := hpd
    simp
  have htz : (n : ZMod p)+1 = 2*(t : ZMod p)^2 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
      congrArg (fun k : ℕ => (k : ZMod p)) ht
  rw [hn,zero_add] at htz
  apply (ZMod.exists_sq_eq_two_iff hp2).mp
  refine ⟨2*(t : ZMod p), ?_⟩
  linear_combination 2*htz

theorem prime_mod_eight_of_quotient_four {a b p : ℕ}
    (ha : Odd a) (hb : Odd b) (hab : a ≤ b)
    (hq : (a+b)^2 = 4*((a+1)*(b+1)))
    (hp : p.Prime) (hpd : p ∣ a ∨ p ∣ b) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  obtain ⟨t,hta,htb⟩ := consecutive_squares ha hb hab hq
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    rcases hpd with hd | hd
    · obtain ⟨j,hj⟩ := hd
      obtain ⟨k,hk⟩ := ha
      omega
    · obtain ⟨j,hj⟩ := hd
      obtain ⟨k,hk⟩ := hb
      omega
  rcases hpd with hpd | hpd
  · exact prime_mod_eight_of_twice_square hp hp2 hpd hta
  · exact prime_mod_eight_of_twice_square hp hp2 hpd htb

theorem scaled_difference_congruence {g x y z : ℕ} {r s : ℤ}
    (hgy : Odd (g*y)) (hxz : Odd (x*z)) (ho : g*y ≤ x*z)
    (hq : (g*y+x*z)^2 = 4*((g*y+1)*(x*z+1)))
    (hs : ((x : ℤ)*z+1)*s = ((g : ℤ)*y-1)^2) :
    (y : ℤ) ∣ (((x : ℤ)^3*s-(y : ℤ)^3*r)-3*(x : ℤ)^3)^2-8*(x : ℤ)^6 := by
  obtain ⟨t, hfirst, hsecond⟩ := consecutive_squares hgy hxz ho hq
  have hfirst' : (g : ℤ)*y+1 = 2*(t : ℤ)^2 := by exact_mod_cast hfirst
  have hsecond' : (x : ℤ)*z+1 = 2*((t : ℤ)+1)^2 := by exact_mod_cast hsecond
  have hs' : s = 2*((t : ℤ)-1)^2 := by
    have hsub : (g : ℤ)*y-1 = 2*(t : ℤ)^2-2 := by linarith only [hfirst']
    apply mul_left_cancel₀ (show (x : ℤ)*z+1 ≠ 0 by positivity)
    rw [hs, hsub, hsecond']
    ring
  have ht : (y : ℤ) ∣ 2*(t : ℤ)^2-1 := ⟨g, by linear_combination -hfirst'⟩
  let U := (x : ℤ)^3*s-(y : ℤ)^3*r-3*(x : ℤ)^3
  let V := 4*(x : ℤ)^3*t
  have hUV : (y : ℤ) ∣ U+V := ⟨(g : ℤ)*x^3-(y : ℤ)^2*r, by
    dsimp [U,V]
    linear_combination (x : ℤ)^3*hs'-(x : ℤ)^3*hfirst'⟩
  change (y : ℤ) ∣ U^2-8*(x : ℤ)^6
  rw [show U^2-8*(x : ℤ)^6 =
      (U-V)*(U+V)+(8*(x : ℤ)^6)*(2*(t : ℤ)^2-1) by dsimp [V]; ring]
  exact dvd_add (dvd_mul_of_dvd_right hUV (U-V))
    (dvd_mul_of_dvd_right ht (8*(x : ℤ)^6))

theorem fixed_difference_bound {y : ℕ} {d : ℤ}
    (h : (y : ℤ) ∣ (d-3)^2-8) : y ≤ ((d-3)^2-8).natAbs := by
  have hn : (d-3)^2-8 ≠ 0 := by
    intro he
    have he' : (d-3)^2 = 8 := sub_eq_zero.mp he
    have hs : (d-3).natAbs^2 = 8 := by
      calc
        (d-3).natAbs^2 = ((d-3)^2).natAbs := (Int.natAbs_pow _ _).symm
        _ = (8 : ℤ).natAbs := congrArg Int.natAbs he'
        _ = 8 := by decide +kernel
    have hroot : (d-3).natAbs = 2 := by
      rw [← Nat.sqrt_eq' (d-3).natAbs, hs]
      exact (Nat.eq_sqrt'.2 ⟨by decide, by decide⟩).symm
    rw [hroot] at hs
    norm_num at hs
  have hpos : 0 < ((d-3)^2-8).natAbs := Int.natAbs_pos.mpr hn
  obtain ⟨k,hk⟩ := h
  have hk' : ((d-3)^2-8).natAbs = y*k.natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hk
  exact Nat.le_of_dvd hpos ⟨k.natAbs,hk'⟩

theorem difference_at_least_ten {y d : ℕ} (hy : 33 ≤ y) (hd : 0 < d)
    (he : d % 2 = 0) (hc : (y : ℤ) ∣ ((d : ℤ)-3)^2-8) : 10 ≤ d := by
  by_contra! hl
  have hb := fixed_difference_bound hc
  interval_cases d <;> (try norm_num at he) <;> norm_num at hb <;> omega

private theorem delta_constraints {g y z : ℕ}
    (hg : 1 < g) (hy : 3 ≤ y) (hgo : Odd g)
    (hyo : Odd y) (hzo : Odd z) (ho : g*y ≤ z)
    (hf : (g+1)*(y*z+1) ∣ (g+y*z)^2)
    (hh : (g*y+1)*(z+1) ∣ (g*y+z)^2) :
    ∃ d : ℕ, 0 < d ∧ d < 2*(y-1) ∧ d % 2 = 0 ∧
      (g+1 ∣ ((y+1)*(d+(y-1)*y*(1+2*y)))^2) ∧
      (g*y+1 ∣ ((y+1)*(d+(y-1)*(y+2)))^2) ∧
      ((g*y+z)^2 = 4*((g*y+1)*(z+1)) → (y : ℤ) ∣ ((d : ℤ)-3)^2-8) := by
  obtain ⟨r, hr'⟩ := largeComponent_dvd g (y*z) hf
  obtain ⟨s, hs'⟩ := largeComponent_dvd (g*y) z hh
  have hr := hr'.symm
  have hs := hs'.symm
  have hrpos : 0 < r := by
    have hden : 0 < (((y*z : ℕ) : ℤ)+1) := by positivity
    have hn : 0 < ((g : ℤ)-1)^2 := by
      have hg' : (1 : ℤ) < g := by exact_mod_cast hg
      exact pow_pos (sub_pos.mpr hg') _
    by_contra! hle
    exact hn.not_ge (hr ▸ mul_nonpos_of_nonneg_of_nonpos hden.le hle)
  obtain ⟨u,hu⟩ := even_partner g (y*z) hgo (hyo.mul hzo) hf hr
  obtain ⟨v,hv⟩ := even_partner (g*y) z (hgo.mul hyo) hzo hh hs
  push_cast at hr hs
  have ho' : (g : ℤ)*y ≤ z := by exact_mod_cast ho
  have hg' : (2 : ℤ) ≤ g := by exact_mod_cast (show 2 ≤ g by omega)
  have hy' : (1 : ℤ) < y := by exact_mod_cast (show 1 < y by omega)
  let d := s-(y : ℤ)^3*r
  have hd : (0 : ℤ) < d ∧ d < 2*((y : ℤ)-1) := by
    simpa [d] using difference_bounds (g := (g : ℤ)) (x := 1)
      hg' (by decide) hy' (by simpa using ho') hrpos (by simpa using hr)
      (by simpa using hs)
  let D := d.toNat
  have hD : (D : ℤ) = d := Int.toNat_of_nonneg hd.1.le
  have hDb : 0 < D ∧ D < 2*(y-1) := by
    have hy0 : 1 ≤ y := by omega
    have hd' : (0 : ℤ) < D ∧ (D : ℤ) < 2*(((y-1 : ℕ) : ℤ)) := by
      rw [hD, Nat.cast_sub hy0]
      simpa using hd
    exact_mod_cast hd'
  have hDe : D % 2 = 0 := by
    have hf : d = 2*(v-(y : ℤ)^3*u) := by
      dsimp [d]
      rw [hu,hv]
      ring
    omega
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hh
  have hp' : ((g : ℤ)+y*z)^2 = (g+1)*(y*z+1)*(p : ℤ) := by exact_mod_cast hp
  have hq' : ((g : ℤ)*y+z)^2 = (g*y+1)*(z+1)*(q : ℤ) := by exact_mod_cast hq
  have hmain := dual_divisor_bounds (x := 1) (z := (z : ℤ)) (y := (y : ℤ))
    (g := (g : ℤ)) (by positivity) (by positivity) (by simpa using hr) (by simpa using hs)
    (by simpa using hp') (by simpa using hq')
  have hdiv₁ : g+1 ∣ ((y+1)*(D+(y-1)*y*(1+2*y)))^2 := by
    apply Int.natCast_dvd_natCast.mp
    have hy0 : 1 ≤ y := by omega
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_sub hy0, Nat.cast_one, hD]
    simpa [d, add_comm 1 (y : ℤ)] using hmain.1
  have hdiv₂ : g*y+1 ∣ ((y+1)*(D+(y-1)*(y+2)))^2 := by
    apply Int.natCast_dvd_natCast.mp
    have hy0 : 1 ≤ y := by omega
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_sub hy0, Nat.cast_one, hD]
    simpa [d, add_comm 1 (y : ℤ)] using hmain.2
  refine ⟨D,hDb.1,hDb.2,hDe,hdiv₁,hdiv₂,?_⟩
  intro hq4
  have hm := scaled_difference_congruence (x := 1) (r := r)
    (hgo.mul hyo) (by simpa using hzo) (by simpa using ho)
    (by simpa using hq4) (by simpa using hs)
  simpa [hD,d] using hm

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem no_y_through31 {g y z : ℕ}
    (hg : 1 < g) (hy : 3 ≤ y) (hy31 : y ≤ 31) (hgo : Odd g)
    (hyo : Odd y) (hzo : Odd z) (ho : g*y ≤ z)
    (hf : (g+1)*(y*z+1) ∣ (g+y*z)^2)
    (hh : (g*y+1)*(z+1) ∣ (g*y+z)^2) : False := by
  let factoredProduct (fs : List (ℕ × ℕ)) : ℕ :=
    fs.foldr (fun (p,e) n => p^e*n) 1

  let factoredDivisors (fs : List (ℕ × ℕ)) : List ℕ :=
    fs.foldr (fun (p,e) ds =>
      (List.range (e+1)).flatMap fun k => ds.map fun a => p^k*a) [1]

  have mem_factoredDivisors {fs : List (ℕ × ℕ)} {a : ℕ}
      (hp : ∀ p ∈ fs, p.1.Prime) (hd : a ∣ factoredProduct fs) :
      a ∈ factoredDivisors fs := by
    induction fs generalizing a with
    | nil => simp [factoredProduct, factoredDivisors] at hd ⊢; exact hd
    | cons f fs ih =>
      obtain ⟨p,e⟩ := f
      change a ∣ p^e * factoredProduct fs at hd
      obtain ⟨b,c,hb,hc,rfl⟩ := Nat.dvd_mul.mp hd
      obtain ⟨k,hk,rfl⟩ := Nat.dvd_prime_pow (hp (p,e) (by simp)) |>.mp hb
      have hm := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hc
      change p^k*c ∈ (List.range (e+1)).flatMap (fun j =>
        (factoredDivisors fs).map fun v => p^j*v)
      exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨c,hm,rfl⟩⟩

  let discriminant (y d a : ℕ) : ℤ :=
    let Y : ℤ := y
    let D : ℤ := d
    let G : ℤ := (a : ℤ)-1
    ((Y-1)*(D+Y*(Y+1)-2*G*Y^2))^2 - 4*Y^3*(Y-1)*D*(G-1)^2

  let firstConstant (y d : ℕ) : ℕ :=
    ((y+1)*(d+(y-1)*y*(1+2*y)))^2

  let secondConstant (y d : ℕ) : ℕ :=
    ((y+1)*(d+(y-1)*(y+2)))^2

  let excludesRow (y d : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
    (factoredDivisors fs).all fun a =>
      let g := (a-1)/y
      let v := discriminant y d (g+1)
      decide (a % (2*y) ≠ y+1 ∨ a < y*(y*y+2)+1 ∨
        ¬ (g+1 ∣ firstConstant y d) ∨ v.natAbs.sqrt^2 ≠ v.natAbs)

  have nonsquare_of_row {y d g : ℕ} {fs : List (ℕ × ℕ)}
      (hy : 3 ≤ y) (hodd : Odd g)
      (hprod : factoredProduct fs = secondConstant y d)
      (hprime : ∀ p ∈ fs, p.1.Prime) (hcheck : excludesRow y d fs = true)
      (hdvd₁ : g+1 ∣ firstConstant y d) (hdvd₂ : g*y+1 ∣ secondConstant y d)
      (hle : y*y+2 ≤ g) :
      ∀ t : ℤ, discriminant y d (g+1) ≠ t^2 := by
    intro t ht
    have hm := mem_factoredDivisors hprime (hprod ▸ hdvd₂ : g*y+1 ∣ factoredProduct fs)
    have hc := of_decide_eq_true (List.all_eq_true.mp hcheck (g*y+1) hm)
    have hypos : 0 < y := by omega
    have hgfun : (g*y+1-1)/y = g := by simp [Nat.mul_div_cancel _ hypos]
    change (g*y+1) % (2*y) ≠ y+1 ∨ g*y+1 < y*(y*y+2)+1 ∨
      ¬ ((g*y+1-1)/y+1 ∣ firstConstant y d) ∨
        (discriminant y d ((g*y+1-1)/y+1)).natAbs.sqrt^2 ≠
          (discriminant y d ((g*y+1-1)/y+1)).natAbs at hc
    rw [hgfun] at hc
    rcases hc with h | h | h | h
    · apply h
      obtain ⟨k,hk⟩ := hodd
      rw [show g*y+1=(y+1)+(2*y)*k by rw [hk]; ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · exact h.not_ge (Nat.add_le_add_right
        (by simpa only [mul_comm y] using Nat.mul_le_mul_right y hle) 1)
    · exact h hdvd₁
    · apply h
      rw [ht, Int.natAbs_pow, Nat.sqrt_eq']

  have certified_rows (y d : ℕ) (hy : 3 ≤ y) (hy31 : y ≤ 31) (hyo : y % 2 = 1)
      (hd : 0 < d) (hdhi : d < 2*(y-1)) (hde : d % 2 = 0) :
      ∃ fs : List (ℕ × ℕ), factoredProduct fs = secondConstant y d ∧
        (∀ p ∈ fs, p.1.Prime) ∧ excludesRow y d fs = true := by
    interval_cases y <;> interval_cases d <;> first | omega | skip
    · refine ⟨[(2, 8), (3, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 4), (5, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (3, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 2), (17, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (7, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (29, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (3, 2), (5, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (31, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 18)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 4), (5, 4)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (5, 2), (23, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (5, 2), (47, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (3, 2), (5, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (5, 2), (7, 4)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (5, 6)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 2), (5, 2), (17, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 4), (11, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 2), (67, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (3, 2), (17, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 4), (23, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 2), (5, 2), (7, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 2), (71, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (3, 6)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 2), (73, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 2), (37, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (7, 4), (13, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (7, 2), (23, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 2), (7, 2), (31, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (7, 2), (47, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (5, 2), (7, 2), (19, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 14), (3, 2), (7, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (7, 2), (97, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (7, 6)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 4), (7, 2), (11, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (5, 4), (7, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (7, 2), (101, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 16), (3, 2), (5, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (11, 4)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (61, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (3, 2), (41, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 14), (31, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (5, 6)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (3, 4), (7, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (127, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 24)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (3, 2), (43, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (5, 2), (13, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (131, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 14), (3, 2), (11, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 8), (17, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 4), (7, 2), (11, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 4), (5, 2), (31, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 6), (13, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 4), (157, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 4), (79, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 6), (53, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 14), (3, 4), (5, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 4), (7, 2), (23, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 12)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 4), (163, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 4), (41, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 6), (5, 2), (11, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 4), (83, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 4), (167, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (5, 4), (19, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (5, 2), (191, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 18), (3, 2), (5, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (5, 2), (193, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (5, 2), (97, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 2), (5, 4), (13, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (5, 2), (7, 4)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (5, 2), (197, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 4), (5, 2), (11, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (5, 2), (199, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (5, 6)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 2), (5, 2), (67, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (5, 2), (101, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (5, 2), (7, 2), (29, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (3, 2), (5, 2), (17, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (5, 4), (41, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (5, 2), (103, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 2), (7, 2), (11, 4)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (11, 2), (29, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (11, 2), (233, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 4), (11, 2), (13, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (5, 2), (11, 2), (47, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (11, 2), (59, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 2), (11, 2), (79, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (7, 2), (11, 2), (17, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (11, 2), (239, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (3, 2), (5, 2), (11, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (11, 2), (241, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (11, 6)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 10), (11, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (11, 2), (61, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (5, 2), (7, 4), (11, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 2), (11, 2), (41, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (11, 2), (13, 2), (19, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (11, 2), (31, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 2), (11, 2), (83, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (3, 4), (23, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 2), (277, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (3, 2), (139, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 6), (31, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 14), (3, 2), (5, 2), (7, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 2), (281, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (3, 4), (47, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 2), (283, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (3, 2), (71, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 4), (5, 2), (19, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (3, 2), (11, 2), (13, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 2), (7, 2), (41, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 18), (3, 6)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 2), (17, 4)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (3, 2), (5, 2), (29, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 4), (97, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (3, 2), (73, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 2), (293, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (3, 4), (7, 4)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 2), (5, 2), (59, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 14), (3, 2), (37, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (5, 4), (13, 4)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (13, 2), (163, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 2), (13, 2), (109, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (13, 2), (41, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (7, 2), (13, 2), (47, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 2), (5, 2), (11, 2), (13, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (13, 2), (331, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (13, 2), (83, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 4), (13, 2), (37, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (13, 2), (167, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (5, 2), (13, 2), (67, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (3, 2), (7, 2), (13, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (13, 2), (337, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (13, 6)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 2), (13, 2), (113, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (5, 2), (13, 2), (17, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (11, 2), (13, 2), (31, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 4), (13, 2), (19, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (7, 6), (13, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (13, 2), (43, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 2), (5, 2), (13, 2), (23, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (13, 2), (173, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (13, 2), (347, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 6), (7, 4)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (7, 2), (379, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (5, 2), (7, 2), (19, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 2), (7, 2), (127, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (7, 2), (191, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (7, 2), (383, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 20), (3, 2), (7, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (5, 2), (7, 4), (11, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (7, 2), (193, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 4), (7, 2), (43, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (7, 2), (97, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (7, 2), (389, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 2), (5, 2), (7, 2), (13, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (7, 2), (17, 2), (23, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (7, 6)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 2), (7, 2), (131, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (7, 2), (197, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (5, 2), (7, 2), (79, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (3, 4), (7, 2), (11, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (7, 2), (397, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (7, 2), (199, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 2), (7, 4), (19, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 14), (5, 4), (7, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (7, 2), (401, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 2), (7, 2), (67, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 4), (5, 4), (29, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 2), (5, 2), (109, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 2), (5, 2), (19, 2), (23, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 4), (5, 2), (73, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 2), (5, 2), (439, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (3, 2), (5, 4), (11, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 6), (5, 2), (7, 4)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 2), (5, 2), (13, 2), (17, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 2), (5, 2), (443, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 4), (5, 2), (37, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 2), (5, 4), (89, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 2), (5, 2), (223, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 4), (5, 2), (149, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 16), (3, 2), (5, 2), (7, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 2), (5, 2), (449, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 6), (5, 6)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 2), (5, 2), (11, 2), (41, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 2), (5, 2), (113, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 4), (5, 2), (151, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 2), (5, 2), (227, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 2), (5, 4), (7, 2), (13, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 10), (3, 4), (5, 2), (19, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 2), (5, 2), (457, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 6), (3, 2), (5, 2), (229, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 8), (5, 2), (17, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 8), (3, 2), (5, 4), (23, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 4), (3, 2), (5, 2), (461, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 20), (31, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (7, 2), (71, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 14), (3, 2), (83, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (499, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 16), (5, 6)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (3, 2), (167, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 14), (251, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (503, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 18), (3, 4), (7, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (5, 2), (101, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 14), (11, 2), (23, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (3, 2), (13, 4)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 16), (127, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (509, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 14), (3, 2), (5, 2), (17, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (7, 2), (73, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 30)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (3, 6), (19, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 14), (257, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (5, 2), (103, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 16), (3, 2), (43, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (11, 2), (47, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 14), (7, 2), (37, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (3, 2), (173, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 18), (5, 2), (13, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (521, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 14), (3, 4), (29, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 12), (523, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
    · refine ⟨[(2, 16), (131, 2)], by decide, ?_, by decide +kernel⟩
      simp [List.mem_cons]
      try norm_num
  obtain ⟨_, hybound⟩ := one_component_bounds hg ho hf
  obtain ⟨r, hr'⟩ := largeComponent_dvd g (y*z) hf
  obtain ⟨s, hs'⟩ := largeComponent_dvd (g*y) z hh
  have hr := hr'.symm
  have hs := hs'.symm
  have hrpos : 0 < r := by
    have hden : 0 < (((y*z : ℕ) : ℤ)+1) := by positivity
    have hn : 0 < ((g : ℤ)-1)^2 := by
      have hg' : (1 : ℤ) < g := by exact_mod_cast hg
      exact pow_pos (sub_pos.mpr hg') _
    by_contra! hle
    exact hn.not_ge (hr ▸ mul_nonpos_of_nonneg_of_nonpos hden.le hle)
  obtain ⟨u,hu⟩ := even_partner g (y*z) hgo (hyo.mul hzo) hf hr
  obtain ⟨v,hv⟩ := even_partner (g*y) z (hgo.mul hyo) hzo hh hs
  push_cast at hr hs
  have ho' : (g : ℤ)*y ≤ z := by exact_mod_cast ho
  have hg' : (2 : ℤ) ≤ g := by exact_mod_cast (show 2 ≤ g by omega)
  have hy' : (1 : ℤ) < y := by exact_mod_cast (show 1 < y by omega)
  let d := s-(y : ℤ)^3*r
  have hd : (0 : ℤ) < d ∧ d < 2*((y : ℤ)-1) := by
    simpa [d] using difference_bounds (g := (g : ℤ)) (x := 1)
      hg' (by decide) hy' (by simpa using ho') hrpos (by simpa using hr)
      (by simpa using hs)
  let D := d.toNat
  have hD : (D : ℤ) = d := Int.toNat_of_nonneg hd.1.le
  have hDb : 0 < D ∧ D < 2*(y-1) := by
    have hy0 : 1 ≤ y := by omega
    have hd' : (0 : ℤ) < D ∧ (D : ℤ) < 2*(((y-1 : ℕ) : ℤ)) := by
      rw [hD, Nat.cast_sub hy0]
      simpa using hd
    exact_mod_cast hd'
  have hDe : D % 2 = 0 := by
    have hf : d = 2*(v-(y : ℤ)^3*u) := by
      dsimp [d]
      rw [hu,hv]
      ring
    omega
  have hyo' : y % 2 = 1 := by obtain ⟨k,hk⟩ := hyo; omega
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hh
  have hp' : ((g : ℤ)+y*z)^2 = (g+1)*(y*z+1)*(p : ℤ) := by exact_mod_cast hp
  have hq' : ((g : ℤ)*y+z)^2 = (g*y+1)*(z+1)*(q : ℤ) := by exact_mod_cast hq
  have hmain := dual_divisor_bounds (x := 1) (z := (z : ℤ)) (y := (y : ℤ))
    (g := (g : ℤ)) (by positivity) (by positivity) (by simpa using hr) (by simpa using hs)
    (by simpa using hp') (by simpa using hq')
  have hdiv₁ : g+1 ∣ firstConstant y D := by
    apply Int.natCast_dvd_natCast.mp
    have hy0 : 1 ≤ y := by omega
    simp only [firstConstant, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_sub hy0, Nat.cast_one, hD]
    simpa [d, add_comm 1 (y : ℤ)] using hmain.1
  have hdiv₂ : g*y+1 ∣ secondConstant y D := by
    apply Int.natCast_dvd_natCast.mp
    have hy0 : 1 ≤ y := by omega
    simp only [secondConstant, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_sub hy0, Nat.cast_one, hD]
    simpa [d, add_comm 1 (y : ℤ)] using hmain.2
  obtain ⟨fs,hprod,hprime,hrow⟩ := certified_rows y D hy hy31 hyo' hDb.1 hDb.2 hDe
  have hdiscr := nonsquare_of_row hy hgo hprod hprime hrow hdiv₁ hdiv₂ (by simpa [pow_two] using hybound)
  have hdelta : ((z : ℤ)+1)*d =
      ((y : ℤ)-1)*(2*(g : ℤ)*y-y-1-(y : ℤ)^2*r) := by
    dsimp [d]
    linear_combination hs - (y : ℤ)^2*hr
  have hquad : d*(((g : ℤ)-1)^2+((y : ℤ)-1)*r) =
      (y : ℤ)*r*((y : ℤ)-1)*(2*(g : ℤ)*y-y-1-(y : ℤ)^2*r) := by
    rw [show ((g : ℤ)-1)^2+((y : ℤ)-1)*r = y*r*(z+1) by linear_combination -hr]
    linear_combination ((y : ℤ)*r)*hdelta
  let A : ℤ := (y : ℤ)^3*((y : ℤ)-1)
  let B : ℤ := ((y : ℤ)-1)*(d+(y : ℤ)*(y+1)-2*(g : ℤ)*y^2)
  apply hdiscr (2*A*r+B)
  dsimp [discriminant,A,B]
  rw [hD]
  linear_combination (-4*(y : ℤ)^3*((y : ℤ)-1))*hquad

private theorem lower_quotient {a b q : ℕ} (ha : 7 ≤ a) (hab : a ≤ b)
    (he : (a+b)^2 = q*((a+1)*(b+1))) : 4 ≤ q := by
  have ha' : (7 : ℤ) ≤ a := by exact_mod_cast ha
  have hb' : (7 : ℤ) ≤ b := by exact_mod_cast (ha.trans hab)
  have he' : ((a : ℤ)+b)^2 = (q : ℤ)*((a+1)*(b+1)) := by exact_mod_cast he
  have hs : (3 : ℤ)*((a+1)*(b+1)) < ((a : ℤ)+b)^2 := by
    nlinarith [sq_nonneg ((a : ℤ)-b),
      mul_nonneg (show 0 ≤ (a : ℤ)-7 by omega) (show 0 ≤ (b : ℤ)-7 by omega)]
  rw [he'] at hs
  have hp : (0 : ℤ) ≤ ((a : ℤ)+1)*(b+1) := by positivity
  have hc : 3 < q := by exact_mod_cast lt_of_mul_lt_mul_right hs hp
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem no_delta_through64 {g y d : ℕ}
    (hy : 33 ≤ y) (hd : 10 ≤ d) (hd64 : d ≤ 64) (he : d % 2 = 0)
    (hgo : Odd g) (hgb : y*y+2 ≤ g)
    (hn : (y : ℤ) ∣ ((d : ℤ)-3)^2-8)
    (hx : g+1 ∣ ((y+1)*(d+(y-1)*y*(1+2*y)))^2) (hz : g*y+1 ∣ ((y+1)*(d+(y-1)*(y+2)))^2) :
    False := by
  let factoredProduct (fs : List (ℕ × ℕ)) : ℕ :=
    fs.foldr (fun (p,e) n => p^e*n) 1

  let factoredDivisors (fs : List (ℕ × ℕ)) : List ℕ :=
    fs.foldr (fun (p,e) ds =>
      (List.range (e+1)).flatMap fun k => ds.map fun a => p^k*a) [1]

  have mem_factoredDivisors {fs : List (ℕ × ℕ)} {a : ℕ}
      (hp : ∀ p ∈ fs, p.1.Prime) (hd : a ∣ factoredProduct fs) :
      a ∈ factoredDivisors fs := by
    induction fs generalizing a with
    | nil => simp [factoredProduct, factoredDivisors] at hd ⊢; exact hd
    | cons f fs ih =>
      obtain ⟨p,e⟩ := f
      change a ∣ p^e * factoredProduct fs at hd
      obtain ⟨b,c,hb,hc,rfl⟩ := Nat.dvd_mul.mp hd
      obtain ⟨k,hk,rfl⟩ := Nat.dvd_prime_pow (hp (p,e) (by simp)) |>.mp hb
      have hm := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hc
      change p^k*c ∈ (List.range (e+1)).flatMap (fun j =>
        (factoredDivisors fs).map fun v => p^j*v)
      exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨c,hm,rfl⟩⟩

  let firstConstant (y d : ℕ) : ℕ :=
    ((y+1)*(d+(y-1)*y*(1+2*y)))^2

  let secondConstant (y d : ℕ) : ℕ :=
    ((y+1)*(d+(y-1)*(y+2)))^2

  let norm (d : ℕ) : ℕ := (d-3)^2-8

  let noCandidate (y d : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
    (factoredDivisors fs).all fun a =>
      decide (a % (2*y) ≠ y+1 ∨ a < y*(y*y+2)+1 ∨
        ¬ ((a-1)/y+1 ∣ firstConstant y d))

  let checkedRows (d : ℕ) (fs : List (ℕ × ℕ))
      (table : List (ℕ × List (ℕ × ℕ))) : Bool :=
    (factoredDivisors fs).all fun y =>
      if y < 33 then true else
        let row := ((table.find? fun q => q.1 == y).getD (y,[])).2
        decide (factoredProduct row = secondConstant y d) &&
          noCandidate y d row

  have certificate (d : ℕ) (h₁ : 10 ≤ d) (h₂ : d ≤ 64) (he : d % 2 = 0) :
      ∃ fs : List (ℕ × ℕ), ∃ table : List (ℕ × List (ℕ × ℕ)),
        factoredProduct fs = norm d ∧ (∀ p ∈ fs, p.1.Prime) ∧
          (∀ row ∈ table, ∀ p ∈ row.2, p.1.Prime) ∧ checkedRows d fs table = true := by
    interval_cases d <;> first | omega | skip
    · refine ⟨[(41,1)], [(41, [(2,4), (3,2), (5,2), (7,2), (173,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(73,1)], [(73, [(2,6), (3,2), (11,2), (37,2), (41,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(113,1)], [(113, [(2,4), (3,4), (7,2), (19,2), (307,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(7,1), (23,1)], [(161, [(2,10), (3,8), (7,2), (233,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(7,1), (31,1)], [(217, [(2,4), (3,4), (11,2), (109,2), (239,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(281,1)], [(281, [(2,6), (3,4), (5,2), (47,2), (1321,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(353,1)], [(353, [(2,4), (3,2), (11,2), (13,2), (19,2), (23,2), (59,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(433,1)], [(433, [(2,8), (3,2), (7,2), (31,2), (41,2), (191,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(521,1)], [(521, [(2,4), (3,6), (11,2), (13,2), (29,2), (317,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(617,1)], [(617, [(2,6), (3,2), (7,2), (103,2), (13619,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(7,1), (103,1)], [(103, [(2,10), (3,2), (5,2), (13,2), (179,2)]), (721, [(2,4), (3,2), (5,2), (7,2), (19,4), (37,2), (67,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl | rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(7,2), (17,1)], [(49, [(2,10), (5,6), (31,2)]), (119, [(2,8), (3,8), (5,4), (53,2)]), (833, [(2,12), (3,4), (139,2), (7237,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl | rfl | rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> norm_num
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> norm_num
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(953,1)], [(953, [(2,4), (3,4), (11,4), (13,2), (17,4), (53,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(23,1), (47,1)], [(47, [(2,10), (3,2), (5,2), (229,2)]), (1081, [(2,6), (3,4), (541,2), (32491,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl | rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> norm_num
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(1217,1)], [(1217, [(2,4), (3,4), (7,2), (19,2), (29,2), (13003,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(1361,1)], [(1361, [(2,8), (3,2), (5,2), (11,4), (227,2), (383,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(17,1), (89,1)], [(89, [(2,4), (3,4), (5,6), (7,2), (23,2)]), (1513, [(2,4), (3,2), (7,2), (757,2), (54541,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl | rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(7,1), (239,1)], [(239, [(2,10), (3,8), (5,2), (1063,2)]), (1673, [(2,6), (3,8), (7,4), (11,2), (31,2), (433,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl | rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> norm_num
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(7,1), (263,1)], [(263, [(2,10), (3,2), (11,4), (1579,2)]), (1841, [(2,4), (3,2), (23,2), (307,2), (73721,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl | rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> norm_num
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(2017,1)], [(2017, [(2,10), (3,2), (11,2), (13,2), (593,2), (1009,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(31,1), (71,1)], [(71, [(2,12), (3,6), (5,2), (43,2)]), (2201, [(2,4), (3,4), (5,4), (79,2), (367,2), (409,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl | rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> norm_num
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(2393,1)], [(2393, [(2,6), (3,4), (7,2), (13,2), (19,2), (29,4), (131,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(2593,1)], [(2593, [(2,4), (3,6), (1297,2), (124561,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(2801,1)], [(2801, [(2,8), (3,4), (7,2), (11,2), (31,2), (137,2), (467,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(7,1), (431,1)], [(431, [(2,14), (3,6), (31,2), (751,2)]), (3017, [(2,4), (3,2), (7,2), (29,2), (41,2), (503,2), (547,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl | rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> norm_num
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(7,1), (463,1)], [(463, [(2,10), (3,2), (5,2), (13,2), (19,2), (29,4)]), (3241, [(2,6), (3,2), (5,2), (13,2), (19,2), (709,2), (1621,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl | rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(23,1), (151,1)], [(151, [(2,10), (11,2), (19,2), (523,2)]), (3473, [(2,4), (3,6), (11,2), (31,2), (193,2), (5897,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl | rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> norm_num
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · refine ⟨[(47,1), (79,1)], [(47, [(2,10), (3,2), (19,2), (61,2)]), (79, [(2,10), (5,2), (3191,2)]), (3713, [(2,14), (3,2), (619,2), (215471,2)])], by decide, ?_, ?_, by decide +kernel⟩
      · simp [List.mem_cons]
        try norm_num
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl | rfl | rfl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> norm_num
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> norm_num
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hn' : y ∣ norm d := by
    apply Int.natCast_dvd_natCast.mp
    have hd3 : 3 ≤ d := by omega
    have hd8 : 8 ≤ (d-3)^2 := by
      have ht := Nat.pow_le_pow_left (show 7 ≤ d-3 by omega) 2
      omega
    simpa only [norm, Nat.cast_sub hd8, Nat.cast_pow, Nat.cast_sub hd3,
      Nat.cast_ofNat] using hn
  obtain ⟨fs,table,hfs,hprime,htable,hcheck⟩ := certificate d hd hd64 he
  have hyMem := mem_factoredDivisors hprime (hfs ▸ hn' : y ∣ factoredProduct fs)
  have hyCheck := List.all_eq_true.mp hcheck y hyMem
  let row := ((table.find? fun q => q.1 == y).getD (y,[])).2
  change (if y < 33 then true else
    decide (factoredProduct row = secondConstant y d) &&
      noCandidate y d row) = true at hyCheck
  simp only [if_neg (not_lt.mpr hy), Bool.and_eq_true] at hyCheck
  obtain ⟨hprod,hrow⟩ := hyCheck
  have hrowPrime : ∀ p ∈ row, p.1.Prime := by
    cases heq : table.find? (fun q => q.1 == y) with
    | none => simp [row,heq]
    | some a => simpa [row,heq] using htable a (List.mem_of_find?_eq_some heq)
  have haMem := mem_factoredDivisors hrowPrime
    ((of_decide_eq_true hprod) ▸ hz : g*y+1 ∣ factoredProduct row)
  have hc := of_decide_eq_true (List.all_eq_true.mp hrow (g*y+1) haMem)
  have hypos : 0 < y := by omega
  have hgfun : (g*y+1-1)/y = g := by simp [Nat.mul_div_cancel _ hypos]
  change (g*y+1) % (2*y) ≠ y+1 ∨ g*y+1 < y*(y*y+2)+1 ∨
    ¬ ((g*y+1-1)/y+1 ∣ firstConstant y d) at hc
  rw [hgfun] at hc
  rcases hc with h | h | h
  · apply h
    obtain ⟨k,hk⟩ := hgo
    rw [show g*y+1=(y+1)+(2*y)*k by rw [hk]; ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · exact h.not_ge (Nat.add_le_add_right
      (by simpa only [mul_comm y] using Nat.mul_le_mul_right y hgb) 1)
  · exact h hx

def H1 : Prop :=
  ∀ g y z d : ℕ,
    1 < g → 33 ≤ y → Odd g → Odd y → Odd z → g*y ≤ z →
    (g+1)*(y*z+1) ∣ (g+y*z)^2 →
    0 < d → d < 2*(y-1) → d % 2 = 0 →
    (g+1 ∣ ((y+1)*(d+(y-1)*y*(1+2*y)))^2) →
    (g*y+1 ∣ ((y+1)*(d+(y-1)*(y+2)))^2) →
    (∀ p : ℕ, p.Prime → p ∣ g*y*z → p % 8 = 1 ∨ p % 8 = 7) →
    ((y : ℤ) ∣ ((d : ℤ)-3)^2-8) → 66 ≤ d →
    (g*y+z)^2 = 4*((g*y+1)*(z+1)) → g = z

def H2 : Prop :=
  ∀ g y z d q : ℕ,
    1 < g → 33 ≤ y → Odd g → Odd y → Odd z → g*y ≤ z →
    (g+1)*(y*z+1) ∣ (g+y*z)^2 →
    0 < d → d < 2*(y-1) → d % 2 = 0 →
    (g+1 ∣ ((y+1)*(d+(y-1)*y*(1+2*y)))^2) →
    (g*y+1 ∣ ((y+1)*(d+(y-1)*(y+2)))^2) →
    5 ≤ q → (g*y+z)^2 = q*((g*y+1)*(z+1)) → g = z

theorem main : H1 → H2 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1.H1 := by
  intro hfour hlarge g y z hg hy hgo hyo hzo ho hf hh
  have hy3 : 3 ≤ y := by omega
  by_cases hy31 : y ≤ 31
  · exact (no_y_through31 hg hy3 hy31 hgo hyo hzo ho hf hh).elim
  have hy33 : 33 ≤ y := by obtain ⟨k,hk⟩ := hyo; omega
  obtain ⟨d,hd,hdhi,hde,hdvd₁,hdvd₂,hcong⟩ := delta_constraints hg hy3 hgo hyo hzo ho hf hh
  obtain ⟨q,hq⟩ := hh
  rw [mul_comm _ q] at hq
  have hgy : 7 ≤ g*y := by
    have h := Nat.mul_le_mul_right y (show 1 ≤ g by omega)
    simp only [one_mul] at h
    omega
  have hqlo := lower_quotient hgy ho hq
  by_cases he : q = 4
  · rw [he] at hq
    have hprime (p : ℕ) (hp : p.Prime) (hdp : p ∣ g*y*z) :
        p % 8 = 1 ∨ p % 8 = 7 :=
      prime_mod_eight_of_quotient_four (hgo.mul hyo) hzo ho hq hp (hp.dvd_mul.mp hdp)
    have hten := difference_at_least_ten hy33 hd hde (hcong hq)
    have hbg : y*y+2 ≤ g := by
      simpa [pow_two] using (one_component_bounds hg ho hf).2
    by_cases hd64 : d ≤ 64
    · exact (no_delta_through64 hy33 hten hd64 hde hgo hbg (hcong hq) hdvd₁ hdvd₂).elim
    have h66 : 66 ≤ d := by omega
    exact hfour g y z d hg hy33 hgo hyo hzo ho hf hd hdhi hde hdvd₁ hdvd₂ hprime (hcong hq) h66 hq
  · exact hlarge g y z d q hg hy33 hgo hyo hzo ho hf hd hdhi hde hdvd₁ hdvd₂ (by omega) hq

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1



-- Step Arxiv.1601.03081.crystals_components_unique.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Arxiv.1601.03081.crystals_components_unique.R1.H2.R1.H2.R1.H1.R1
-- Credit: @sebastianbachmaier
-- H1 := ∀ g y z d : ℕ,     1 < g → 33 ≤ y → Odd g → Odd y → Odd z → g*y ≤ z →     (g+1)*(y*z+1) ∣ (g+y*z)^2 →     0 < d → d < 2*(y-1) → d % 2 = 0 →     (g+1 ∣ ((y+1)*(d+(y-1)*y*(1+2*y)))^2) →     (g*y+1 ∣ ((y+1)*(d+(y-1)*(y+2)))^2) →     (∀ p : ℕ, p.Prime → p ∣ g*y*z → p % 8 = 1 ∨ p % 8 = 7) →     ((y : ℤ) ∣ ((d : ℤ)-3)^2-8) → 66 ≤ d →     (g*y+z)^2 = 4*((g*y+1)*(z+1)) → g = z

namespace CrystalMirror

lemma step1 (m t a w : ℤ) (h1 : m*a = 2*t^2 - 1)
    (hw : (a-1)^2 = (2*m*t^2 + 4*m*t + m + 1) * w) :
    ∃ j : ℤ, -(8*m*t*(m-1)^2) - (m+1)^4 + 8*m*(m+1) = (2*m*t^2 + 4*m*t + m + 1) * j :=
  ⟨8*m - m^4*w + (2*m*t^2 + 4*m*t + m + 1) + 2*(-(4*m*t) - (m+1)^2), by
    linear_combination (-m^4) * hw
      + m*(m^2*(a-1) + (2*m*t^2 + 4*m*t + m + 1) + (-(4*m*t) - (m+1)^2)) * h1⟩

lemma mirror (m t a : ℤ) (hm : 33 ≤ m) (ht : 1 ≤ t) (ha : 2 ≤ a) (h1 : m*a = 2*t^2 - 1)
    (hdiv : (2*m*t^2 + 4*m*t + m + 1) ∣ (a-1)^2) :
    (∃ r : ℤ, 0 < r ∧ r < m ∧ m ≤ 290 ∧
        2*r*(r + 4*m^2 + 2) + 2*m + 5 = m^3 + 4*m^2 + 16*r*m) ∨
      (t ≤ 5*m ∧ m ≤ 49) := by
  have hdiv' := hdiv
  obtain ⟨w, hw⟩ := hdiv
  obtain ⟨j, hR⟩ := step1 m t a w h1 hw
  have hm0 : (0:ℤ) ≤ m := by linarith
  have hm1 : (0:ℤ) ≤ m - 1 := by linarith
  have ht0 : (0:ℤ) ≤ t := by linarith
  have hmt : (0:ℤ) ≤ m*t := mul_nonneg hm0 ht0
  have hmtt : (0:ℤ) ≤ m*t*t := mul_nonneg hmt ht0
  have hD : (0:ℤ) < 2*m*t^2 + 4*m*t + m + 1 := by linarith [hmtt, hmt]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, j + 1 = m * k :=
    ⟨(-(8*t*(m-1)^2) + 8*(m+1) - (m^3+4*m^2+6*m+4)) - j*(2*t^2 + 4*t + 1), by
      linear_combination (-1 : ℤ) * hR⟩
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have hk1 : k ≤ -1 := by omega
    have hmk : m * k ≤ m * (-1) := mul_le_mul_of_nonneg_left hk1 hm0
    have hj : j ≤ -(m+1) := by linarith
    have hC : (2*m*t^2 + 4*m*t + m + 1) * j ≤ (2*m*t^2 + 4*m*t + m + 1) * (-(m+1)) :=
      mul_le_mul_of_nonneg_left hj hD.le
    have htle : t ≤ 5*m := by
      by_contra hcon
      have hcon' : 5*m+1 ≤ t := by omega
      have q1 : (0:ℤ) ≤ m*t*((m+1)*(t-(5*m+1))) :=
        mul_nonneg hmt (mul_nonneg (by linarith) (by linarith))
      have q2 : (0:ℤ) ≤ m*(m^2+16*m-1)*(t-(5*m+1)) :=
        mul_nonneg (mul_nonneg hm0 (by linarith [sq_nonneg m])) (by linarith)
      linarith [hR, hC, q1, q2, pow_nonneg hm0 4, pow_nonneg hm0 3, sq_nonneg m, hm]
    have hm49 : m ≤ 49 := by
      by_contra hcon
      have hm50 : 50 ≤ m := by omega
      have hapos : (0:ℤ) < (a-1)^2 := pow_pos (by linarith) 2
      have hDle : 2*m*t^2 + 4*m*t + m + 1 ≤ (a-1)^2 := Int.le_of_dvd hapos hdiv'
      have hD2 : m^2*(2*m*t^2 + 4*m*t + m + 1) ≤ m^2*(a-1)^2 :=
        mul_le_mul_of_nonneg_left hDle (sq_nonneg m)
      have e : m^2*(a-1)^2 = (2*t^2-1-m)^2 := by
        linear_combination (m*a - m + (2*t^2 - 1 - m)) * h1
      have hma1 : m*1 ≤ m*a := mul_le_mul_of_nonneg_left (by linarith) hm0
      have hpos : (0:ℤ) < (1+m)*(4*t^2-1-m) := mul_pos (by linarith) (by linarith)
      have ht2 : t^2 ≤ 25*m^2 := by
        linarith [mul_nonneg (show (0:ℤ) ≤ 5*m - t by linarith) (show (0:ℤ) ≤ 5*m + t by linarith)]
      have ht4 : t^2*t^2 ≤ t^2*(25*m^2) := mul_le_mul_of_nonneg_left ht2 (sq_nonneg t)
      have q3 : (0:ℤ) ≤ (m-50)*(m^2*t^2) :=
        mul_nonneg (by linarith) (mul_nonneg (sq_nonneg m) (sq_nonneg t))
      have q4 : (0:ℤ) ≤ m^2*(m*t) := mul_nonneg (sq_nonneg m) hmt
      linarith [hD2, e, hpos, ht4, q3, q4, pow_nonneg hm0 3, sq_nonneg m]
    exact Or.inr ⟨htle, hm49⟩
  · subst hk0
    have hj : j = -1 := by linarith
    have hRD : -(8*m*t*(m-1)^2) - (m+1)^4 + 8*m*(m+1) + (2*m*t^2 + 4*m*t + m + 1) = 0 := by
      rw [hj] at hR
      linarith
    obtain ⟨r, hr⟩ : ∃ r : ℤ, r = t - 4*(m-1)^2 + 2 := ⟨_, rfl⟩
    have heq0 : m*(2*r*t - (m+1)*(m^2+3*m-5)) = 0 := by
      rw [hr]
      linear_combination hRD
    have hrt : 2*r*t = (m+1)*(m^2+3*m-5) := by
      rcases mul_eq_zero.mp heq0 with h | h
      · linarith
      · linarith
    have hP : (0:ℤ) < (m+1)*(m^2+3*m-5) := mul_pos (by linarith) (by linarith [sq_nonneg m])
    have hrpos : 0 < r := by
      by_contra hcon
      have h' : t*r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (by linarith)
      linarith [hrt, hP, h']
    have htr : t = r + 4*(m-1)^2 - 2 := by linarith [hr]
    have heq : 2*r*(r + 4*m^2 + 2) + 2*m + 5 = m^3 + 4*m^2 + 16*r*m := by
      linear_combination hrt - (2*r)*htr
    have hrm : r < m := by
      by_contra hcon
      have q6 : (0:ℤ) ≤ m*(m-2)*(r-m) :=
        mul_nonneg (mul_nonneg hm0 (by linarith)) (by linarith)
      have q7 : (0:ℤ) ≤ m^2*(7*m-20) := mul_nonneg (sq_nonneg m) (by linarith)
      linarith [heq, q6, q7, sq_nonneg r, hrpos, hm]
    have hm290 : m ≤ 290 := by
      by_contra hcon
      have hm291 : 291 ≤ m := by omega
      have hc0 : (0:ℤ) ≤ 32*m^2 - 64*m + 16 := by
        linarith [mul_nonneg hm0 (show (0:ℤ) ≤ m - 2 by linarith)]
      rcases le_or_gt (8*r) (m+5) with h8 | h8
      · have hA := mul_le_mul h8
          (show 8*r + (32*m^2 - 64*m + 16) ≤ (m+5) + (32*m^2 - 64*m + 16) by linarith)
          (by linarith) (by linarith)
        linarith [hA, heq, sq_nonneg m, hm291]
      · have h8' : m + 6 ≤ 8*r := by omega
        have hA := mul_le_mul h8'
          (show (m+6) + (32*m^2 - 64*m + 16) ≤ 8*r + (32*m^2 - 64*m + 16) by linarith)
          (by linarith) (by linarith)
        linarith [hA, heq,
          mul_nonneg (show (0:ℤ) ≤ m - 291 by linarith) (show (0:ℤ) ≤ m - 1 by linarith)]
    exact Or.inl ⟨r, hrpos, hrm, hm290, heq⟩
  · exfalso
    have hk1 : (1:ℤ) ≤ k := by omega
    have hmk : m * 1 ≤ m * k := mul_le_mul_of_nonneg_left hk1 hm0
    have hj : 0 ≤ j := by linarith
    have hDj : (0:ℤ) ≤ (2*m*t^2 + 4*m*t + m + 1) * j := mul_nonneg hD.le hj
    have q8 : (0:ℤ) ≤ m*t*(m-1)^2 := mul_nonneg hmt (sq_nonneg (m-1))
    have ha484 : (484:ℤ) ≤ (m+1)^2 := by
      linarith [mul_nonneg (show (0:ℤ) ≤ m - 21 by linarith) (show (0:ℤ) ≤ m + 23 by linarith)]
    have hb484 : 484 * (m+1)^2 ≤ (m+1)^2 * (m+1)^2 :=
      mul_le_mul_of_nonneg_right ha484 (sq_nonneg (m+1))
    linarith [hR, hDj, q8, hb484, sq_nonneg m, hm]

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && allBelow f n

lemma allBelow_sound (f : ℕ → Bool) :
    ∀ n, allBelow f n = true → ∀ t, t < n → f t = true := by
  intro n
  induction n with
  | zero => intro _ t ht; omega
  | succ n ih =>
    intro h t ht
    have h2 : (f n && allBelow f n) = true := h
    rw [Bool.and_eq_true] at h2
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h' | h'
    · exact ih h2.2 t h'
    · rw [h']; exact h2.1

def chkR (m r : ℕ) : Bool :=
  decide (2*r*(r + 4*(m*m) + 2) + 2*m + 5 ≠ m*m*m + 4*(m*m) + 16*r*m)

def chkD (m t : ℕ) : Bool :=
  decide (¬ ((2*(t*t) - 1) % m = 0 ∧ 2 ≤ (2*(t*t) - 1)/m ∧
    (((2*(t*t) - 1)/m - 1)*((2*(t*t) - 1)/m - 1)) % (m*(2*((t+1)*(t+1)) - 1) + 1) = 0))

lemma checkR :
    allBelow (fun m => decide (m < 33) || allBelow (fun r => chkR m r) m) 291 = true := by
  decide +kernel

lemma checkD :
    allBelow (fun m => decide (m < 33) || allBelow (fun t => chkD m t) (5*m+1)) 50 = true := by
  decide +kernel

end CrystalMirror

theorem sol_H1 : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro g y z d hg hy hgo hyo hzo hle hdvd hd0 hd1 hd2 hgd hgd' hprime hyd hd66 hq
  exfalso
  obtain ⟨t, ht1, ht2⟩ :=
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1.consecutive_squares
      (hgo.mul hyo) hzo hle hq
  have hdz :=
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1.largeComponent_dvd
      g (y*z) hdvd
  have ht0 : 0 < t := by
    by_contra h0
    have h00 : t = 0 := by omega
    rw [h00] at ht1
    norm_num at ht1
  have h1z : (g:ℤ)*(y:ℤ) + 1 = 2*(t:ℤ)^2 := by exact_mod_cast ht1
  have h1 : (y:ℤ)*(g:ℤ) = 2*(t:ℤ)^2 - 1 := by linarith
  have h2z : (z:ℤ) + 1 = 2*((t:ℤ)+1)^2 := by exact_mod_cast ht2
  have hz : (z:ℤ) = 2*((t:ℤ)+1)^2 - 1 := by linarith
  have hdivZ : (y:ℤ)*(z:ℤ) + 1 ∣ ((g:ℤ)-1)^2 := by exact_mod_cast hdz
  have hdiv' : (2*(y:ℤ)*(t:ℤ)^2 + 4*(y:ℤ)*(t:ℤ) + (y:ℤ) + 1) ∣ ((g:ℤ)-1)^2 := by
    have e : 2*(y:ℤ)*(t:ℤ)^2 + 4*(y:ℤ)*(t:ℤ) + (y:ℤ) + 1 = (y:ℤ)*(z:ℤ) + 1 := by
      rw [hz]; ring
    rw [e]; exact hdivZ
  rcases CrystalMirror.mirror (y:ℤ) (t:ℤ) (g:ℤ) (by omega) (by omega) (by omega) h1 hdiv' with
    ⟨r, hr0, hrm, hm290, heq⟩ | ⟨ht5, hm49⟩
  · lift r to ℕ using hr0.le
    have hrm' : r < y := by exact_mod_cast hrm
    have heq' : 2*r*(r + 4*(y*y) + 2) + 2*y + 5 = y*y*y + 4*(y*y) + 16*r*y := by
      have h : 2*(r:ℤ)*((r:ℤ) + 4*((y:ℤ)*(y:ℤ)) + 2) + 2*(y:ℤ) + 5
          = (y:ℤ)*(y:ℤ)*(y:ℤ) + 4*((y:ℤ)*(y:ℤ)) + 16*(r:ℤ)*(y:ℤ) := by
        linear_combination heq
      exact_mod_cast h
    have hc : (decide (y < 33) || CrystalMirror.allBelow (fun r => CrystalMirror.chkR y r) y) = true :=
      CrystalMirror.allBelow_sound _ 291 CrystalMirror.checkR y (by omega)
    rw [Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with hc | hc
    · omega
    · have hc2 : CrystalMirror.chkR y r = true := CrystalMirror.allBelow_sound _ y hc r hrm'
      unfold CrystalMirror.chkR at hc2
      exact (of_decide_eq_true hc2) heq'
  · have ht5' : t < 5*y+1 := by omega
    have hc : (decide (y < 33) || CrystalMirror.allBelow (fun t => CrystalMirror.chkD y t) (5*y+1)) = true :=
      CrystalMirror.allBelow_sound _ 50 CrystalMirror.checkD y (by omega)
    rw [Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with hc | hc
    · omega
    · have hc2 : CrystalMirror.chkD y t = true :=
        CrystalMirror.allBelow_sound _ (5*y+1) hc t ht5'
      unfold CrystalMirror.chkD at hc2
      have h2 := of_decide_eq_true hc2
      have hsq1 : (t+1)^2 = (t+1)*(t+1) := pow_two _
      have hsq0 : t^2 = t*t := pow_two _
      have hcomm : g*y = y*g := Nat.mul_comm g y
      have e1 : 2*(t*t) - 1 = y*g := by omega
      have e2 : 2*((t+1)*(t+1)) - 1 = z := by omega
      have hypos : 0 < y := by omega
      have hdn : y*z+1 ∣ (g-1)*(g-1) := by
        have ha1 : ((g - 1 : ℕ) : ℤ) = (g:ℤ) - 1 := by omega
        have e3 : (((g-1)*(g-1) : ℕ) : ℤ) = ((g:ℤ)-1)^2 := by
          rw [Nat.cast_mul, ha1, pow_two]
        have e4 : ((y*z+1 : ℕ) : ℤ) = (y:ℤ)*(z:ℤ)+1 := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        apply Int.natCast_dvd_natCast.mp
        rw [e3, e4]; exact hdivZ
      refine h2 ⟨?_, ?_, ?_⟩
      · rw [e1]; exact Nat.mul_mod_right y g
      · rw [e1, Nat.mul_div_cancel_left g hypos]; omega
      · rw [e1, e2, Nat.mul_div_cancel_left g hypos]; exact Nat.mod_eq_zero_of_dvd hdn



/-
Combined proof for hypothesis H2 of reduction
Arxiv.1601.03081.crystals_components_unique.R1.H2.R1.H2.R1.H1.R1.

Assembles sub-reduction R1 with proved hypotheses H1 and H2.
-/


/- Bound the second quotient of the shared-factor pair by the gcd of the two sums. -/

namespace CrystalVieta

theorem quotient_residues {q : ℕ} (hq : 2 ≤ q) :
    ∀ u v : ℕ, 0 < u → u ≤ v → (u+v-1)^2 = q*u*v →
      (u % q = 1 ∧ v % q = 0) ∨ (u % q = 0 ∧ v % q = 1) := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro v hu huv heq
    by_cases hu1 : u = 1
    · subst u
      have hvPos : 0 < v := by omega
      have he : v*v = q*v := by simpa [pow_two] using heq
      have hvq : v = q := Nat.eq_of_mul_eq_mul_right hvPos (by simpa [Nat.mul_comm] using he)
      subst v
      left
      constructor
      · exact Nat.mod_eq_of_lt (by omega)
      · simp
    · have hu2 : 2 ≤ u := by omega
      let w : ℤ := ((q : ℤ)-2)*u+2-v
      have huvpos : 1 ≤ u+v := by omega
      have heqZ : ((u : ℤ)+(v : ℤ)-1)^2 = (q : ℤ)*u*v := by
        have hc := congrArg (fun n : ℕ => (n : ℤ)) heq
        simpa only [Nat.cast_pow, Nat.cast_sub huvpos, Nat.cast_add, Nat.cast_one,
          Nat.cast_mul] using hc
      have hwprod : (v : ℤ)*w = ((u : ℤ)-1)^2 := by
        dsimp [w]
        nlinarith [heqZ]
      have hvZ : 0 < (v : ℤ) := by exact_mod_cast (show 0 < v by omega)
      have huZ : 2 ≤ (u : ℤ) := by exact_mod_cast hu2
      have hwpos : 0 < w := by nlinarith [hwprod]
      have hwlt : w < u := by
        by_contra h
        have huw : (u : ℤ) ≤ w := by omega
        have huuv : (u : ℤ)*(u : ℤ) ≤ (u : ℤ)*(v : ℤ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast huv) (by positivity)
        have huwprod : (u : ℤ)*(v : ℤ) ≤ w*(v : ℤ) :=
          mul_le_mul_of_nonneg_right huw (by positivity)
        nlinarith [hwprod]
      have hwCast : (w.toNat : ℤ) = w := Int.toNat_of_nonneg (le_of_lt hwpos)
      have hwNatPos : 0 < w.toNat := by
        have hwNatPosZ : (0 : ℤ) < (w.toNat : ℤ) := by rw [hwCast]; exact hwpos
        exact_mod_cast hwNatPosZ
      have hwNatLt : w.toNat < u := by
        have hwNatLtZ : (w.toNat : ℤ) < u := by rw [hwCast]; exact hwlt
        exact_mod_cast hwNatLtZ
      have hnewZ : (w+(u : ℤ)-1)^2 = (q : ℤ)*w*u := by
        dsimp [w]
        nlinarith [heqZ]
      have hNatCast : ((w.toNat+u-1 : ℕ) : ℤ) = (w.toNat : ℤ)+(u : ℤ)-1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ w.toNat+u)]
        simp only [Nat.cast_add, Nat.cast_one]
      have hnewZ' : ((w.toNat+u-1 : ℕ) : ℤ)^2 =
          (q : ℤ)*(w.toNat : ℤ)*u := by
        calc
          _ = ((w.toNat : ℤ)+(u : ℤ)-1)^2 := by rw [hNatCast]
          _ = (w+(u : ℤ)-1)^2 := by rw [hwCast]
          _ = (q : ℤ)*w*u := hnewZ
          _ = (q : ℤ)*(w.toNat : ℤ)*u := by nlinarith [hwCast]
      have hnew : (w.toNat+u-1)^2 = q*w.toNat*u := by exact_mod_cast hnewZ'
      have hres := ih w.toNat hwNatLt u hwNatPos (Nat.le_of_lt hwNatLt) hnew
      have hsum : (w.toNat : ℕ)+v+2*u = q*u+2 := by
        dsimp [w] at hwCast
        have hwCastN : (w.toNat : ℤ) = ((q : ℤ)-2)*u+2-v := hwCast
        have hwCastN' : ((w.toNat : ℕ) : ℤ) + v + 2*u = (q : ℤ)*u+2 := by
          nlinarith [hwCastN]
        exact_mod_cast hwCastN'
      have hmod0 : (w.toNat+v+2*u) % q = 2 % q := by
        rw [hsum]
        simp [Nat.add_mod]
      have hmod : (((w.toNat % q)+(v % q)+2*(u % q)) % q) = 2 % q := by
        simpa [Nat.add_mod] using hmod0
      rcases hres with ⟨hwu, huv0⟩ | ⟨hwu0, huv1⟩
      · right
        have hv1 : v % q = 1 := by
          rw [hwu, huv0] at hmod
          simp only [Nat.add_zero, Nat.mul_zero] at hmod
          have hxlt : v % q < q := Nat.mod_lt _ (by omega)
          by_cases hq2 : q = 2
          · subst q
            norm_num at hmod
            omega
          · have hq3 : 3 ≤ q := by omega
            have hq2mod : 2 % q = 2 := Nat.mod_eq_of_lt (by omega)
            rw [hq2mod] at hmod
            have hmod1 : (1+v%q)%q = 2 := hmod
            by_cases hlt : 1+v%q < q
            · rw [Nat.mod_eq_of_lt hlt] at hmod1
              omega
            · have hx : 1+v%q=q := by omega
              rw [hx, Nat.mod_self] at hmod1
              omega
        exact ⟨huv0, hv1⟩
      · left
        have hv0 : v % q = 0 := by
          rw [hwu0, huv1] at hmod
          simp only [Nat.zero_add, Nat.mul_one] at hmod
          have hxlt : v % q < q := Nat.mod_lt _ (by omega)
          by_cases hq2 : q = 2
          · subst q
            norm_num at hmod
            omega
          · have hq3 : 3 ≤ q := by omega
            have hq2mod : 2 % q = 2 := Nat.mod_eq_of_lt (by omega)
            rw [hq2mod] at hmod
            have hmod1 : (v%q+2)%q = 2 := hmod
            by_cases hlt : v%q+2 < q
            · rw [Nat.mod_eq_of_lt hlt] at hmod1
              omega
            · have hqle : q ≤ v%q+2 := by omega
              have hqtop : v%q+2 ≤ q+1 := by omega
              by_cases heq : v%q+2=q
              · rw [heq, Nat.mod_self] at hmod1
                omega
              · have heq' : v%q+2=q+1 := by omega
                rw [heq'] at hmod1
                have hqplus : (q+1)%q=1 := by
                  rw [Nat.add_comm, Nat.add_mod_right 1 q]
                  exact Nat.mod_eq_of_lt (by omega)
                rw [hqplus] at hmod1
                omega
        exact ⟨huv1, hv0⟩

theorem quotient_sum_dvd {q u v : ℕ} (hq : 2 ≤ q) (hu : 0 < u)
    (huv : u ≤ v) (heq : (u+v-1)^2 = q*u*v) : q ∣ u+v-1 := by
  rcases quotient_residues hq u v hu huv heq with ⟨hu1,hv0⟩ | ⟨hu0,hv1⟩
  · have hsum : (u+v)%q = 1 := by
      rw [Nat.add_mod, hu1, hv0]
      exact Nat.mod_eq_of_lt (by omega)
    have hdecomp := Nat.mod_add_div (u+v) q
    rw [hsum] at hdecomp
    refine ⟨(u+v)/q, ?_⟩
    omega
  · have hsum : (u+v)%q = 1 := by
      rw [Nat.add_mod, hu0, hv1]
      exact Nat.mod_eq_of_lt (by omega)
    have hdecomp := Nat.mod_add_div (u+v) q
    rw [hsum] at hdecomp
    refine ⟨(u+v)/q, ?_⟩
    omega

theorem odd_crystal_factor {a b q : ℕ} (ha : Odd a) (hb : Odd b)
    (ha1 : 1 < a) (hb1 : 1 < b) (hq : 2 ≤ q)
    (heq : (a+b)^2 = q*((a+1)*(b+1))) :
    ∃ r : ℕ, Odd r ∧ (a+b)*r = a*b+1 ∧ r+1 ∣ a+b := by
  obtain ⟨x,hax⟩ := ha
  obtain ⟨y,hby⟩ := hb
  let u := x+1
  let v := y+1
  have hau : a+1=2*u := by dsimp [u]; omega
  have hbv : b+1=2*v := by dsimp [v]; omega
  have hu2 : 2 ≤ u := by dsimp [u]; omega
  have hv2 : 2 ≤ v := by dsimp [v]; omega
  have hsum : a+b=2*(u+v-1) := by omega
  have hquot : (u+v-1)^2=q*u*v := by
    have h := heq
    rw [hsum,hau,hbv] at h
    nlinarith [h]
  have hdiv : q ∣ u+v-1 := by
    by_cases huv : u ≤ v
    · exact quotient_sum_dvd hq (by omega) huv hquot
    · have hvu : v ≤ u := by omega
      have hquot' : (v+u-1)^2=q*v*u := by
        simpa [Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm] using hquot
      have hdiv' := quotient_sum_dvd hq (by omega) hvu hquot'
      simpa [Nat.add_comm] using hdiv'
  obtain ⟨k,hk⟩ := hdiv
  have hn : u+v=q*k+1 := by omega
  have hquot' : (q*k)^2=q*u*v := by rw [← hk]; exact hquot
  have hcancel : q*(q*k^2)=q*(u*v) := by
    calc
      q*(q*k^2)=(q*k)^2 := by ring
      _=q*u*v := hquot'
      _=q*(u*v) := by ring
  have hqPos : 0 < q := by omega
  have huvprod : u*v=q*k^2 := (Nat.eq_of_mul_eq_mul_left hqPos hcancel).symm
  have hkpos : 1 ≤ k := by
    by_contra h
    have hk0 : k=0 := by omega
    rw [hk0] at hk
    omega
  let r := 2*k-1
  have hrplus : r+1=2*k := by dsimp [r]; omega
  have hrodd : Odd r := by
    refine ⟨k-1, ?_⟩
    dsimp [r]
    omega
  have hsum2 : a+b=2*q*k := by rw [hsum,hk]; ring
  have habprod : a*b+1=(a+b)*r := by
    dsimp [r]
    nlinarith [huvprod, hn, hau, hbv, hsum2]
  refine ⟨r, hrodd, habprod.symm, ?_⟩
  refine ⟨q, ?_⟩
  rw [hrplus, hsum2]
  ring

theorem coprime_of_crystal_factor {a b r : ℕ}
    (h : (a+b)*r=a*b+1) : Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  let g := Nat.gcd a b
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hsum : g ∣ a+b := Nat.dvd_add hga hgb
  have hprod : g ∣ a*b := dvd_mul_of_dvd_left hga b
  have hsuccessor : g ∣ a*b+1 := by
    rw [← h]
    exact dvd_mul_of_dvd_left hsum r
  have hsuccessorZ : (g : ℤ) ∣ (a : ℤ)*(b : ℤ)+1 := by exact_mod_cast hsuccessor
  have hprodZ : (g : ℤ) ∣ (a : ℤ)*(b : ℤ) := by exact_mod_cast hprod
  have honeZ : (g : ℤ) ∣ 1 := by
    have hdiff : (g : ℤ) ∣ (a : ℤ)*(b : ℤ)+1-(a : ℤ)*(b : ℤ) :=
      dvd_sub hsuccessorZ hprodZ
    have hdiffEq : (a : ℤ)*(b : ℤ)+1-(a : ℤ)*(b : ℤ)=1 := by ring
    rw [hdiffEq] at hdiff
    exact hdiff
  have hone : g ∣ 1 := by exact_mod_cast honeZ
  exact Nat.dvd_one.mp hone

theorem shared_sum_gcd_bound {g y z : ℕ} (hg : 2 ≤ g) (hy : 2 ≤ y)
    (hcop : Nat.Coprime g z)
    (hfirst : g+y*z ∣ g*y*z+1) (hsecond : g*y+z ∣ g*y*z+1) :
    z < g*Nat.gcd (g+y*z) (g*y+z) ∧
      Nat.gcd (g+y*z) (g*y+z) ∣ y^2-1 := by
  let s₁ := g+y*z
  let s₂ := g*y+z
  let D := Nat.gcd s₁ s₂
  have hD1 : D ∣ s₁ := by dsimp [D]; exact Nat.gcd_dvd_left _ _
  have hD2 : D ∣ s₂ := by dsimp [D]; exact Nat.gcd_dvd_right _ _
  have hys₂ : D ∣ y*s₂ := dvd_mul_of_dvd_right hD2 y
  have hySq : 1 ≤ y^2 := by nlinarith [hy]
  have hgGrow : g ≤ g*y^2 := by
    calc
      g = g*1 := by omega
      _ ≤ g*y^2 := Nat.mul_le_mul_left g hySq
  have hs₁le : s₁ ≤ y*s₂ := by
    dsimp [s₁,s₂]
    calc
      g+y*z ≤ g*y^2+y*z := Nat.add_le_add_right hgGrow _
      _ = y*(g*y+z) := by ring
  have hDg : D ∣ y*s₂-s₁ := Nat.dvd_sub hys₂ hD1
  have hdiff₁ : y*s₂-s₁ = g*(y^2-1) := by
    apply (Nat.sub_eq_iff_eq_add hs₁le).2
    calc
      y*s₂ = g*y^2+y*z := by dsimp [s₂]; ring
      _ = (g*y^2-g)+g+y*z := by rw [Nat.sub_add_cancel hgGrow]
      _ = g*(y^2-1)+s₁ := by
        rw [Nat.mul_sub_left_distrib]
        simp only [Nat.mul_one]
        dsimp [s₁]
        ring
  rw [hdiff₁] at hDg
  have hys₁ : D ∣ y*s₁ := dvd_mul_of_dvd_right hD1 y
  have hs₂le : s₂ ≤ y*s₁ := by
    dsimp [s₁,s₂]
    have hzGrow : z ≤ z*y^2 := by
      calc
        z = z*1 := by omega
        _ ≤ z*y^2 := Nat.mul_le_mul_left z hySq
    calc
      g*y+z ≤ g*y+z*y^2 := Nat.add_le_add_left hzGrow _
      _ = y*(g+y*z) := by ring
  have hDz : D ∣ y*s₁-s₂ := Nat.dvd_sub hys₁ hD2
  have hdiff₂ : y*s₁-s₂ = z*(y^2-1) := by
    apply (Nat.sub_eq_iff_eq_add hs₂le).2
    calc
      y*s₁ = g*y+y^2*z := by dsimp [s₁]; ring
      _ = (z*y^2-z)+g*y+z := by
        have hzGrow : z ≤ z*y^2 := by nlinarith [hy]
        have hcancel := Nat.sub_add_cancel hzGrow
        calc
          _ = g*y+(z*y^2-z+z) := by rw [hcancel]; ring
          _ = (z*y^2-z)+g*y+z := by omega
      _ = z*(y^2-1)+s₂ := by
        rw [Nat.mul_sub_left_distrib]
        simp only [Nat.mul_one]
        dsimp [s₂]
        ring
  rw [hdiff₂] at hDz
  have hDcommon : D ∣ Nat.gcd (g*(y^2-1)) (z*(y^2-1)) := Nat.dvd_gcd hDg hDz
  have hDtarget : D ∣ y^2-1 := by
    rw [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul] at hDcommon
    exact hDcommon
  have hy2pos : 0 < y^2-1 := by
    have hySq2 : 2 ≤ y^2 := by nlinarith [hy]
    omega
  have hDbound : D ≤ y^2-1 := Nat.le_of_dvd hy2pos hDtarget
  have hLcmDvd : s₁.lcm s₂ ∣ g*y*z+1 := Nat.lcm_dvd hfirst hsecond
  have hNpos : 0 < g*y*z+1 := by positivity
  have hLcmBound : s₁.lcm s₂ ≤ g*y*z+1 := Nat.le_of_dvd hNpos hLcmDvd
  have hprodLcm : D*(s₁.lcm s₂) = s₁*s₂ := by
    dsimp [D]
    exact Nat.gcd_mul_lcm s₁ s₂
  have hprodBound : s₁*s₂ ≤ D*(g*y*z+1) := by
    rw [← hprodLcm]
    exact Nat.mul_le_mul_left D hLcmBound
  have hDpos : 0 < D := by
    apply Nat.gcd_pos_of_pos_left
    dsimp [s₁]
    positivity
  have hzD : z < g*D := by
    by_contra hnot
    have hlarge : g*D ≤ z := by omega
    have hbase : D*(g*y*z) ≤ (y*z)*z := by
      calc
        D*(g*y*z) = (y*z)*(g*D) := by ring
        _ ≤ (y*z)*z := Nat.mul_le_mul_left (y*z) hlarge
    have hfactor : 1 ≤ g*z := by nlinarith [hg,hDpos]
    have hDlt : D < y^2+1 := by omega
    have hrest : D < (y^2+1)*(g*z) := by
      calc
        D < y^2+1 := hDlt
        _ ≤ (y^2+1)*(g*z) := by
          have h := Nat.mul_le_mul_left (y^2+1) hfactor
          simpa only [Nat.mul_one] using h
    have hexp : s₁*s₂ = (y*z)*z+(y^2+1)*(g*z)+g^2*y := by
      dsimp [s₁,s₂]
      ring
    have hrestLower : (y*z)*z+(y^2+1)*(g*z) ≤ s₁*s₂ := by
      rw [hexp]
      omega
    have hstrict : D*(g*y*z+1) < s₁*s₂ := by
      calc
        D*(g*y*z+1) = D*(g*y*z)+D := by ring
        _ ≤ (y*z)*z+D := Nat.add_le_add_right hbase D
        _ < (y*z)*z+(y^2+1)*(g*z) := Nat.add_lt_add_left hrest _
        _ ≤ s₁*s₂ := hrestLower
    omega
  exact ⟨hzD,hDtarget⟩

theorem quotient_times_y_gcd_bound {g y z q : ℕ} (hg : 2 ≤ g) (hy : 2 ≤ y)
    (hgy : g*y ≤ z) (hgz : z < g*Nat.gcd (g+y*z) (g*y+z))
    (hq : (g*y+z)^2=q*((g*y+1)*(z+1))) :
    y*q < Nat.gcd (g+y*z) (g*y+z)+3*y := by
  let D := Nat.gcd (g+y*z) (g*y+z)
  have hgpos : 0 < g := by omega
  have hypos : 0 < y := by omega
  have hzpos : 0 < z := lt_of_lt_of_le (Nat.mul_pos hgpos hypos) hgy
  have hqpos : 0 < q := by
    by_contra hn
    have : q=0 := by omega
    rw [this] at hq
    have hsq : 0 < (g*y+z)^2 := Nat.pow_pos (by omega : 0 < g*y+z)
    nlinarith
  have hDpos : 0 < D := by
    dsimp [D]
    apply Nat.gcd_pos_of_pos_left
    positivity
  have hDgz : z^2 < g*D*z := by
    have := Nat.mul_lt_mul_of_pos_right hgz hzpos
    nlinarith [this]
  have hgy2 : (g*y)^2 ≤ g*y*z := by
    have := Nat.mul_le_mul_left (g*y) hgy
    nlinarith [this]
  have hcross : y*(g*y+z)^2 < (D+3*y)*(g*y*z) := by
    nlinarith [hDgz, hgy2]
  have hden : g*y*z < (g*y+1)*(z+1) := by nlinarith
  have hqnum : q*((g*y+1)*(z+1)) = (g*y+z)^2 := hq.symm
  have hqgyz : q*(g*y*z) < (g*y+z)^2 := by
    have hmul := Nat.mul_lt_mul_of_pos_left hden hqpos
    calc
      q*(g*y*z) < q*((g*y+1)*(z+1)) := hmul
      _ = (g*y+z)^2 := hqnum
  have hqscaled : y*(q*(g*y*z)) < y*((g*y+z)^2) :=
    Nat.mul_lt_mul_of_pos_left hqgyz hypos
  have hcross' : y*(q*(g*y*z)) < (D+3*y)*(g*y*z) := by
    exact lt_trans hqscaled hcross
  have hfactorpos : 0 < g*y*z := Nat.mul_pos (Nat.mul_pos hgpos hypos) hzpos
  have hcancel : y*q < D+3*y := by
    by_contra hn
    have hle : D+3*y ≤ y*q := by omega
    have hmul := Nat.mul_le_mul_right (g*y*z) hle
    nlinarith [hcross']
  simpa [D] using hcancel

end CrystalVieta

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ g y z d q : ℕ,
    1 < g → 33 ≤ y → Odd g → Odd y → Odd z → g*y ≤ z →
    (g+1)*(y*z+1) ∣ (g+y*z)^2 →
    0 < d → d < 2*(y-1) → d % 2 = 0 →
    (g+1 ∣ ((y+1)*(d+(y-1)*y*(1+2*y)))^2) →
    (g*y+1 ∣ ((y+1)*(d+(y-1)*(y+2)))^2) →
    5 ≤ q → (g*y+z)^2 = q*((g*y+1)*(z+1)) →
    g.Coprime y → g.Coprime z → y.Coprime z →
    (g+y*z ∣ g*y*z+1) → (g*y+z ∣ g*y*z+1) →
    Nat.gcd (g+y*z) (g*y+z) = y^2-1 →
    z < g*(y^2-1) → y*q < (y^2-1)+3*y → False

def H2 : Prop :=
  ∀ g y z d q : ℕ,
    1 < g → 33 ≤ y → Odd g → Odd y → Odd z → g*y ≤ z →
    (g+1)*(y*z+1) ∣ (g+y*z)^2 →
    0 < d → d < 2*(y-1) → d % 2 = 0 →
    (g+1 ∣ ((y+1)*(d+(y-1)*y*(1+2*y)))^2) →
    (g*y+1 ∣ ((y+1)*(d+(y-1)*(y+2)))^2) →
    5 ≤ q → (g*y+z)^2 = q*((g*y+1)*(z+1)) →
    g.Coprime y → g.Coprime z → y.Coprime z →
    (g+y*z ∣ g*y*z+1) → (g*y+z ∣ g*y*z+1) →
    let D := Nat.gcd (g+y*z) (g*y+z)
    D ∣ y^2-1 → D < y^2-1 →
    z < g*D → y*q < D+3*y → 2*q ≤ y+5 → False

theorem crystal_quotient_ge_two {a b q : ℕ} (ha : 1 < a) (hb : 1 < b)
    (heq : (a+b)^2 = q*((a+1)*(b+1))) : 2 ≤ q := by
  have hlt : (a+1)*(b+1) < (a+b)^2 := by
    calc
      _ < (a+b)*(b+1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ ≤ (a+b)*(a+b) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [pow_two]
  by_contra! hq
  have hle := Nat.mul_le_mul_right ((a+1)*(b+1)) (show q ≤ 1 by omega)
  simp only [one_mul, ← heq] at hle
  omega

theorem main : H1 → H2 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro hFull hProper g y z d q hg hy hgo hyo hzo horder hdiv
    hd hdup hde hgd hgd' hq hqeq
  have hg2 : 2 ≤ g := hg
  have hy2 : 2 ≤ y := by omega
  have hgy4 : 4 ≤ g*y := Nat.mul_le_mul hg2 hy2
  have hz2 : 2 ≤ z := by omega
  have hyz4 : 4 ≤ y*z := Nat.mul_le_mul hy2 hz2
  obtain ⟨p,hpeq⟩ := hdiv
  have hpeq' : (g+y*z)^2 = p*((g+1)*(y*z+1)) := by
    simpa only [Nat.mul_comm] using hpeq
  obtain ⟨r,_,hr,_⟩ := CrystalVieta.odd_crystal_factor hgo (hyo.mul hzo)
    hg (by omega) (crystal_quotient_ge_two hg (by omega) hpeq') hpeq'
  obtain ⟨s,_,hs,_⟩ := CrystalVieta.odd_crystal_factor (hgo.mul hyo) hzo
    (by omega) (by omega) (by omega) hqeq
  have hc₁ : g.Coprime (y*z) := CrystalVieta.coprime_of_crystal_factor hr
  have hc₂ : (g*y).Coprime z := CrystalVieta.coprime_of_crystal_factor hs
  obtain ⟨hcy,hcz⟩ := Nat.coprime_mul_iff_right.mp hc₁
  have hyz : y.Coprime z := (Nat.coprime_mul_iff_left.mp hc₂).2
  have hfirst : g+y*z ∣ g*y*z+1 :=
    ⟨r, by simpa only [Nat.mul_assoc] using hr.symm⟩
  have hsecond : g*y+z ∣ g*y*z+1 := ⟨s, hs.symm⟩
  let D := Nat.gcd (g+y*z) (g*y+z)
  obtain ⟨hzD,hDdiv⟩ := CrystalVieta.shared_sum_gcd_bound hg2 hy2 hcz hfirst hsecond
  have hqD := CrystalVieta.quotient_times_y_gcd_bound hg2 hy2 horder hzD hqeq
  change z < g*D at hzD
  change D ∣ y^2-1 at hDdiv
  change y*q < D+3*y at hqD
  exfalso
  by_cases hfull : D = y^2-1
  · exact hFull g y z d q hg hy hgo hyo hzo horder ⟨p,hpeq⟩
      hd hdup hde hgd hgd' hq hqeq hcy hcz hyz hfirst hsecond hfull
      (by simpa only [hfull] using hzD) (by simpa only [hfull] using hqD)
  · have hypos : 0 < y^2-1 := by
      have hySq : 2 ≤ y^2 := by nlinarith [hy2]
      omega
    have hDlt : D < y^2-1 := lt_of_le_of_ne (Nat.le_of_dvd hypos hDdiv) hfull
    obtain ⟨k,hk⟩ := hDdiv
    have hk2 : 2 ≤ k := by
      by_contra! hsmall
      interval_cases k <;> simp at hk <;> omega
    have hDdouble : 2*D ≤ y^2-1 := by
      rw [hk, Nat.mul_comm 2]
      exact Nat.mul_le_mul_left D hk2
    have hqhalf : 2*q ≤ y+5 := by
      by_contra! hlarger
      have hyq : y*(y+6) ≤ y*(2*q) := Nat.mul_le_mul_left y (by omega)
      have hqDouble := Nat.mul_lt_mul_of_pos_left hqD (by decide : 0 < (2 : ℕ))
      have hsub := Nat.sub_le (y^2) 1
      nlinarith only [hyq,hqDouble,hDdouble,hsub]
    exact hProper g y z d q hg hy hgo hyo hzo horder ⟨p,hpeq⟩
      hd hdup hde hgd hgd' hq hqeq hcy hcz hyz hfirst hsecond ⟨k,hk⟩
      hDlt hzD hqD hqhalf

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1


/- Parity obstruction when the gcd of the two component sums is the full value y^2-1.

Both sums divide n+1 with odd cofactors, so after dividing by their gcd both reduced
sums are odd. With gcd equal to y^2-1 the identity y*s2 - s1 = g*(y^2-1) then
forces g = y*alpha - beta to be even, contradicting the oddness of g. -/

namespace OMA.Helpers

theorem odd_reduced_sums {s₁ s₂ r₁ r₂ : ℕ} (hs : 0 < s₁) (hr₁ : Odd r₁) (hr₂ : Odd r₂)
    (h : s₁ * r₁ = s₂ * r₂) :
    s₁ = Nat.gcd s₁ s₂ * (s₁ / Nat.gcd s₁ s₂) ∧ s₂ = Nat.gcd s₁ s₂ * (s₂ / Nat.gcd s₁ s₂) ∧
      Odd (s₁ / Nat.gcd s₁ s₂) ∧ Odd (s₂ / Nat.gcd s₁ s₂) := by
  have hD : 0 < Nat.gcd s₁ s₂ := Nat.gcd_pos_of_pos_left _ hs
  have hcop : Nat.Coprime (s₁ / Nat.gcd s₁ s₂) (s₂ / Nat.gcd s₁ s₂) :=
    Nat.coprime_div_gcd_div_gcd hD
  have hβ : s₁ = Nat.gcd s₁ s₂ * (s₁ / Nat.gcd s₁ s₂) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hα : s₂ = Nat.gcd s₁ s₂ * (s₂ / Nat.gcd s₁ s₂) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  generalize Nat.gcd s₁ s₂ = D at hD hcop hβ hα ⊢
  generalize s₁ / D = β at hcop hβ ⊢
  generalize s₂ / D = α at hcop hα ⊢
  have hrel : β * r₁ = α * r₂ := by
    have h' : D * (β * r₁) = D * (α * r₂) := by
      calc D * (β * r₁) = (D * β) * r₁ := by ring
        _ = s₁ * r₁ := by rw [← hβ]
        _ = s₂ * r₂ := h
        _ = (D * α) * r₂ := by rw [← hα]
        _ = D * (α * r₂) := by ring
    exact Nat.eq_of_mul_eq_mul_left hD h'
  have hnr₁ : ¬ Even r₁ := Nat.not_even_iff_odd.mpr hr₁
  have hnr₂ : ¬ Even r₂ := Nat.not_even_iff_odd.mpr hr₂
  have hβo : Odd β := by
    rcases Nat.even_or_odd β with he | ho
    · exfalso
      have h1 : Even (α * r₂) := by rw [← hrel]; exact he.mul_right r₁
      rcases Nat.even_mul.mp h1 with hae | hre
      · have h2 : (2 : ℕ) = 1 :=
          Nat.eq_one_of_dvd_coprimes hcop (even_iff_two_dvd.mp he) (even_iff_two_dvd.mp hae)
        omega
      · exact hnr₂ hre
    · exact ho
  have hαo : Odd α := by
    rcases Nat.even_or_odd α with he | ho
    · exfalso
      have h1 : Even (β * r₁) := by rw [hrel]; exact he.mul_right r₂
      rcases Nat.even_mul.mp h1 with hbe | hre
      · exact (Nat.not_even_iff_odd.mpr hβo) hbe
      · exact hnr₁ hre
    · exact ho
  exact ⟨hβ, hα, hβo, hαo⟩

end OMA.Helpers


theorem h1_proved :
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro g y z d q hg hy hgo hyo hzo horder hdiv hd hdup hde hgd hgd' hq hqeq
    hcy hcz hyz hfirst hsecond hD hzD hqD
  have hy1 : 1 ≤ y := by omega
  have hgy1 : 1 < g * y := by
    have := Nat.mul_le_mul_right y (show 2 ≤ g by omega)
    omega
  have hz1 : 1 < z := by omega
  have hyz1 : 1 < y * z := by
    have := Nat.mul_le_mul_left y (show 2 ≤ z by omega)
    omega
  obtain ⟨p, hp⟩ := hdiv
  have hpeq : (g + y * z) ^ 2 = p * ((g + 1) * (y * z + 1)) := by
    rw [hp, Nat.mul_comm]
  have hp2 := OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1.crystal_quotient_ge_two
    hg hyz1 hpeq
  obtain ⟨r₁, hr₁o, hr₁, -⟩ := CrystalVieta.odd_crystal_factor hgo (hyo.mul hzo) hg hyz1 hp2 hpeq
  obtain ⟨r₂, hr₂o, hr₂, -⟩ := CrystalVieta.odd_crystal_factor (hgo.mul hyo) hzo hgy1 hz1
    (by omega) hqeq
  have hrel : (g + y * z) * r₁ = (g * y + z) * r₂ := by
    rw [hr₁, hr₂]; ring
  obtain ⟨hβ, hα, hβo, hαo⟩ := OMA.Helpers.odd_reduced_sums (by omega) hr₁o hr₂o hrel
  rw [hD] at hβ hα hβo hαo
  generalize (g + y * z) / (y ^ 2 - 1) = β at hβ hβo
  generalize (g * y + z) / (y ^ 2 - 1) = α at hα hαo
  obtain ⟨e, he⟩ : ∃ e, y ^ 2 = e + 1 := ⟨y ^ 2 - 1, by
    have : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega⟩
  have hee : y ^ 2 - 1 = e := by omega
  rw [hee] at hβ hα
  have hepos : 0 < e := by
    have : 33 * 33 ≤ y ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul hy hy
    omega
  have hid : y * (g * y + z) = (g + y * z) + g * e := by
    have h1 : y * (g * y + z) = g * y ^ 2 + y * z := by ring
    rw [h1, he]; ring
  rw [hα, hβ] at hid
  have hcancel : e * (y * α) = e * (β + g) := by
    calc e * (y * α) = y * (e * α) := by ring
      _ = e * β + g * e := hid
      _ = e * (β + g) := by ring
  have hfin : y * α = β + g := Nat.eq_of_mul_eq_mul_left hepos hcancel
  have hodd : Odd (y * α) := hyo.mul hαo
  have heven : Even (β + g) := hβo.add_odd hgo
  rw [hfin] at hodd
  exact (Nat.not_even_iff_odd.mpr hodd) heven


/- Original full statement of scored event Arxiv.1601.03081.crystals_components_unique.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2. Retains unabridged mathematical proofs of all reduction premises. -/

/- The common multiple of the two component sums has an odd least-common-multiple
cofactor. Accounting for that cofactor and the linear term of the product gives
a stronger quotient bound in both remaining cases. -/

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

private theorem first_component_bound {g y z : ℕ}
    (hg : 2 ≤ g) (ho : g*y ≤ z) (hdiv : g+y*z ∣ g*y*z+1) :
    y^2+1 < g := by
  have hmul : g+y*z ∣ g*(g+y*z) := dvd_mul_left _ _
  have hsub := Nat.dvd_sub hmul hdiv
  have hdiff : g*(g+y*z)-(g*y*z+1)=g^2-1 := by
    have heq : g*(g+y*z)=g*y*z+g^2 := by ring
    omega
  rw [hdiff] at hsub
  have hsq : 1 < g^2 := by nlinarith
  have hs : g+y*z ≤ g^2-1 := Nat.le_of_dvd (by omega) hsub
  have hs' : g+y*z < g^2 := by omega
  have hb := Nat.mul_le_mul_left y ho
  have hgY : g*(y^2+1) ≤ g+y*z := by nlinarith only [hb]
  by_contra! h
  have hmul' := Nat.mul_le_mul_left g h
  nlinarith only [hs',hgY,hmul']

private theorem scaled_bounds {g y z q k D : ℕ}
    (hg : 2 ≤ g) (hy : 2 ≤ y) (ho : g*y ≤ z)
    (hgY : y^2+1 < g) (hD : D ≤ y^2-1) (hk : 0 < k)
    (heq : k*((g+y*z)*(g*y+z))=D*(g*y*z+1))
    (hq : 0 < q) (hquot : (g*y+z)^2=q*((g*y+1)*(z+1))) :
    k*(z+g*y) < g*D ∧ k*y*q < D+2*k*y := by
  have hyp : 0 < y := by omega
  have hgp : 0 < g := by omega
  have hzp : 0 < z := lt_of_lt_of_le (Nat.mul_pos hgp hyp) ho
  have hgz : g ≤ k*(g*z) := by
    calc
      g ≤ g*z := by
        simpa using Nat.mul_le_mul_left g (show 1 ≤ z by omega)
      _ ≤ k*(g*z) := by
        simpa using Nat.mul_le_mul_right (g*z) (show 1 ≤ k by omega)
  have hsmall : D < k*(g*z) := by omega
  have hprod : k*(y*z)*(z+g*y)+k*(g*z)+k*g^2*y =
      D*(g*y*z)+D := by nlinarith only [heq]
  have hless : k*(z+g*y) < g*D := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (y*z) h
    nlinarith only [hh,hprod,hsmall,Nat.zero_le (k*g^2*y)]
  refine ⟨hless, ?_⟩
  have hleft := Nat.mul_lt_mul_of_pos_left hless (Nat.mul_pos hyp hzp)
  have hright := Nat.mul_le_mul_left (k*g*y^2) (show g*y+z ≤ 2*z by omega)
  have hden : g*y*z < (g*y+1)*(z+1) := by nlinarith
  have hqgyz := Nat.mul_lt_mul_of_pos_left hden hq
  rw [← hquot] at hqgyz
  have hscaled := Nat.mul_lt_mul_of_pos_left hqgyz (Nat.mul_pos hk hyp)
  have hout : (k*y*q)*(g*y*z)<(D+2*k*y)*(g*y*z) := by
    nlinarith only [hleft,hright,hscaled]
  exact Nat.lt_of_mul_lt_mul_right hout

private theorem scaled_quotient_lower {g y z q k D r : ℕ}
    (hg : 2 ≤ g) (hy : 4 ≤ y) (hz : 0 < z) (hk : 0 < k)
    (hgY : y^2+1 < g) (hD : D ≤ y^2-1) (hscale : k*(z+g*y) < g*D)
    (hp : k*((g+y*z)*(g*y+z)) = D*(g*y*z+1))
    (hr : (g*y+z)*r = g*y*z+1)
    (hq : (g*y+z)^2 = q*((g*y+1)*(z+1))) : D+k*y < k*y*q := by
  have hsum : 0 < g*y+z := by positivity
  have hden : (g*y+1)*(z+1) = (g*y+z)*(r+1) := by
    nlinarith only [hr]
  have hq' : g*y+z = q*(r+1) := by
    apply Nat.eq_of_mul_eq_mul_left hsum
    rw [hden] at hq
    nlinarith only [hq]
  have hr' : k*(g+y*z)=D*r := by
    apply Nat.eq_of_mul_eq_mul_left hsum
    nlinarith only [hp, congrArg (D*·) hr]
  have hmatch : q*(k*(g+y*z)+D)=D*(g*y+z) := by
    rw [hr']
    nlinarith only [congrArg (D*·) hq']
  have hDy : D ≤ y^2 := by omega
  have hdkg : D ≤ k*g := by
    have hkg : g ≤ k*g := by
      simpa only [one_mul] using Nat.mul_le_mul_right g (show 1 ≤ k by omega)
    exact le_trans (by omega) hkg
  have hdksq : D ≤ k*y^2 := by
    have hyk : y^2 ≤ k*y^2 := by
      simpa only [one_mul] using Nat.mul_le_mul_right (y^2) (show 1 ≤ k by omega)
    exact hDy.trans hyk
  have hyprod := Nat.mul_le_mul_right y (show 2 ≤ y by omega)
  have hycube : 3*y^2 < y^3 := by
    have hk' := Nat.mul_lt_mul_of_pos_right (show 3 < y by omega)
      (show 0 < y^2 by positivity)
    nlinarith only [hk']
  have hsumY : 2*y^2+2*y < y^3 := by
    nlinarith only [hyprod,hycube]
  have hsmall : D*k*g + D^2 + k^2*y*g + k*y*D < k^2*g*y^3 := by
    have hBd := Nat.mul_le_mul_left D hdkg
    have hBy := Nat.mul_le_mul_left (k*y) hdkg
    have hBtwo := Nat.mul_le_mul_left (2*k*g) hdksq
    have hScaledY := Nat.mul_lt_mul_of_pos_left hsumY (show 0 < k^2*g by positivity)
    nlinarith only [hBd,hBy,hBtwo,hScaledY]
  have hzscale := Nat.mul_lt_mul_of_pos_left hscale (show 0 < k*y^2 by positivity)
  have hcross : (D+k*y)*(k*(g+y*z)+D) < (k*y*q)*(k*(g+y*z)+D) := by
    have hqscale := congrArg (fun n => k*y*n) hmatch
    nlinarith only [hzscale,hsmall,hqscale]
  exact Nat.lt_of_mul_lt_mul_right hcross

private theorem quotient_eq_of_interval {D s q : ℕ} (hs : 0 < s)
    (hlo : D+s < s*q) (hhi : s*q < D+2*s) :
    q = D/s+2 := by
  have hlow : s*(D/s) ≤ D := Nat.mul_div_le D s
  have hhigh : D < s*(D/s+1) := by
    nlinarith only [Nat.div_add_mod D s, Nat.mod_lt D hs]
  have hqlo : D/s+2 ≤ q := by
    by_contra! hn
    have h := Nat.mul_le_mul_left s (show q ≤ D/s+1 by omega)
    nlinarith only [h,hlo,hlow]
  have hqhi : q ≤ D/s+2 := by
    by_contra! hn
    have h := Nat.mul_le_mul_left s (show D/s+3 ≤ q by omega)
    nlinarith only [h,hhi,hhigh]
  omega

private theorem cofactor_gap_bound {g y z q k D : ℕ}
    (hg : 0 < g) (hy : 0 < y) (ho : g*y ≤ z) (hq : 5 ≤ q)
    (he : (g*y+z)^2 = q*((g*y+1)*(z+1)))
    (hscale : k*(z+g*y) < g*D) (hlo : D+k*y < k*y*q) :
    let w := k*y*(q-1)-D
    0 < w ∧ (q-3)*w < k*y := by
  let w := k*y*(q-1)-D
  have ha := Nat.mul_add (k*y) (q-1) 1
  rw [show q-1+1=q by omega, mul_one] at ha
  have hw : w+D=k*y*(q-1) := by
    dsimp [w]
    exact Nat.sub_add_cancel (by omega)
  have hwpos : 0 < w := by omega
  have hz : 0 < z := lt_of_lt_of_le (Nat.mul_pos hg hy) ho
  have hden : (g*y)*z < (g*y+1)*(z+1) := by nlinarith
  have hqcomp := Nat.mul_lt_mul_of_pos_left hden (show 0 < q by omega)
  rw [← he] at hqcomp
  have hgyz := Nat.mul_le_mul_left (g*y) ho
  have hg1 : (q-3)*(g*y)*z < z*z := by
    have hsub := congrArg (fun n => n*(g*y)*z) (show q-3+3=q by omega)
    nlinarith only [hsub,hqcomp,hgyz]
  have hg2 := Nat.lt_of_mul_lt_mul_right hg1
  have hscaledq := Nat.mul_lt_mul_of_pos_left hqcomp (show 0 < k*y by
    have : 0 < k := by
      by_contra! h
      have hk0 : k=0 := by omega
      simp [hk0] at hlo
    positivity)
  have hscaledz := Nat.mul_lt_mul_of_pos_left hscale (Nat.mul_pos hy hz)
  have hbetter : (w*z)*(g*y) < (k*g*y^2)*(g*y) := by
    have hWscaled := congrArg (fun n => n*(g*y*z)) hw
    have hAscaled := congrArg (fun n => n*(g*y*z)) ha
    nlinarith only [hscaledq,hscaledz,hWscaled,hAscaled]
  have hWz := Nat.lt_of_mul_lt_mul_right hbetter
  have hWq := Nat.mul_lt_mul_of_pos_left hg2 hwpos
  have hWend : ((q-3)*w)*(g*y) < (k*y)*(g*y) := by
    nlinarith only [hWz,hWq]
  exact ⟨hwpos, Nat.lt_of_mul_lt_mul_right hWend⟩

private theorem quotient_le_cofactor_product {y q k D m : ℕ} (hy : 2 ≤ y)
    (hq : 5 ≤ q) (hm : 2 ≤ m) (hD : y^2-1=D*m)
    (hWpos : 0 < k*y*(q-1)-D) (hgap : (q-3)*(k*y*(q-1)-D)<k*y) :
    q ≤ m*k+2 := by
  let w := k*y*(q-1)-D
  change 0 < w at hWpos
  change (q-3)*w < k*y at hgap
  have hw : w+D=k*y*(q-1) := Nat.sub_add_cancel (by
    dsimp [w] at hWpos
    omega)
  have hD' : D*m+1=y^2 := by
    have hy2 : 1 ≤ y^2 := by nlinarith
    omega
  have hbalance : m*w+y*y=1+y*(m*k*(q-1)) := by
    nlinarith only [congrArg (m*·) hw,hD']
  have hres := congrArg (fun n => n % y) hbalance
  have hres' : (m*w)%y=1 := by
    have hy1 : 1 % y = 1 := Nat.mod_eq_of_lt (by omega)
    simpa [Nat.add_mul_mod_self_left, hy1] using hres
  have hWlarge : y+1 ≤ m*w := by
    by_contra! hn
    rcases lt_or_eq_of_le (show m*w ≤ y by omega) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hres'
      have hmw := Nat.mul_le_mul_left m (show 1 ≤ w by omega)
      omega
    · rw [heq, Nat.mod_self] at hres'
      omega
  have hl := Nat.mul_le_mul_right (q-3) hWlarge
  have hstrict := Nat.mul_lt_mul_of_pos_left hgap (show 0 < m by omega)
  by_contra! hn
  have hqsub : q-3+3=q := by omega
  have hqbound : m*k ≤ q-3 := by omega
  have hmul := Nat.mul_le_mul_right y hqbound
  nlinarith only [hl,hstrict,hmul,Nat.zero_le (q-3)]

private theorem quotient_square_bound {y q k D m : ℕ} (hq : 2 ≤ q)
    (hm : 0 < m) (hD : D*m < y^2) (hupper : k*y*q < D+2*k*y)
    (hcofactor : q ≤ m*k+2) : (q-2)^2 < y := by
  have hsub : q-2+2=q := by omega
  have hs := congrArg (fun n => k*y*n) hsub
  have hu : k*y*(q-2) < D := by nlinarith only [hupper,hs]
  have hm' := Nat.mul_lt_mul_of_pos_right hu hm
  have hsuble : q-2 ≤ m*k := by omega
  have hscaled := Nat.mul_le_mul_right (y*(q-2)) hsuble
  have hh : (q-2)^2*y < y*y := by nlinarith only [hD,hm',hscaled]
  exact Nat.lt_of_mul_lt_mul_right hh

/-- The product plus one is the least common multiple of the two sums. -/
def H1 : Prop :=
  ∀ g y z d q : ℕ,
    1 < g → 33 ≤ y → Odd g → Odd y → Odd z → g*y ≤ z →
    (g+1)*(y*z+1) ∣ (g+y*z)^2 →
    0 < d → d < 2*(y-1) → d % 2 = 0 →
    (g+1 ∣ ((y+1)*(d+(y-1)*y*(1+2*y)))^2) →
    (g*y+1 ∣ ((y+1)*(d+(y-1)*(y+2)))^2) →
    5 ≤ q → (g*y+z)^2 = q*((g*y+1)*(z+1)) →
    g.Coprime y → g.Coprime z → y.Coprime z →
    (g+y*z ∣ g*y*z+1) → (g*y+z ∣ g*y*z+1) →
    let D := Nat.gcd (g+y*z) (g*y+z)
    D ∣ y^2-1 → D < y^2-1 →
    (g+y*z).lcm (g*y+z) = g*y*z+1 →
    z+g*y < g*D → D+y < y*q → y*q < D+2*y → q = D/y+2 → (q-3)*(y*(q-1)-D) < y →
    q ≤ (y^2-1)/D+2 → (q-2)^2 < y → 2*q ≤ y+3 → False

/-- The product plus one is an odd multiple of the least common multiple,
with cofactor at least three. -/
def H2 : Prop :=
  ∀ g y z d q k : ℕ,
    1 < g → 33 ≤ y → Odd g → Odd y → Odd z → g*y ≤ z →
    (g+1)*(y*z+1) ∣ (g+y*z)^2 →
    0 < d → d < 2*(y-1) → d % 2 = 0 →
    (g+1 ∣ ((y+1)*(d+(y-1)*y*(1+2*y)))^2) →
    (g*y+1 ∣ ((y+1)*(d+(y-1)*(y+2)))^2) →
    5 ≤ q → (g*y+z)^2 = q*((g*y+1)*(z+1)) →
    g.Coprime y → g.Coprime z → y.Coprime z →
    (g+y*z ∣ g*y*z+1) → (g*y+z ∣ g*y*z+1) →
    let D := Nat.gcd (g+y*z) (g*y+z)
    D ∣ y^2-1 → D < y^2-1 →
    Odd k → 3 ≤ k → (g+y*z).lcm (g*y+z)*k = g*y*z+1 →
    k*(z+g*y) < g*D → D+k*y < k*y*q → k*y*q < D+2*k*y →
    q = D/(k*y)+2 → (q-3)*(k*y*(q-1)-D) < k*y →
    q ≤ ((y^2-1)/D)*k+2 → (q-2)^2 < y → 3*k*y < D →
    6*q ≤ y+11 → False

theorem main : H1 → H2 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro hOne hMany g y z d q hg hy hgo hyo hzo ho hcr hd hdb hde hdc hdc'
    hq hquot hgy hgz hyz hfirst hsecond
  let D := Nat.gcd (g+y*z) (g*y+z)
  change D ∣ y^2-1 → D < y^2-1 → z < g*D → y*q < D+3*y → 2*q ≤ y+5 → False
  intro hDd hDl _ _ _
  have hg2 : 2 ≤ g := hg
  have hy2 : 2 ≤ y := by omega
  have hgy2 : 1 < g*y := by nlinarith
  have hz2 : 1 < z := by omega
  obtain ⟨k,hk⟩ := Nat.lcm_dvd hfirst hsecond
  have hkpos : 0 < k := by
    by_contra! hk0
    have he : k=0 := by omega
    simp [he] at hk
  obtain ⟨r,hr,he,_⟩ := CrystalVieta.odd_crystal_factor (hgo.mul hyo) hzo
    hgy2 hz2 (by omega) hquot
  have hkodd : Odd k := by
    obtain ⟨u,hu⟩ := Nat.dvd_lcm_right (g+y*z) (g*y+z)
    have hcancel : (g*y+z)*r=(g*y+z)*(u*k) := by
      calc
        (g*y+z)*r = g*y*z+1 := he
        _ = ((g+y*z).lcm (g*y+z))*k := hk
        _ = (g*y+z)*(u*k) := by rw [hu, mul_assoc]
    have hrk : r=u*k := Nat.eq_of_mul_eq_mul_left (by omega) hcancel
    exact hr.of_dvd_nat ⟨u, by simpa [Nat.mul_comm] using hrk⟩
  have hp : k*((g+y*z)*(g*y+z))=D*(g*y*z+1) := by
    calc
      k*((g+y*z)*(g*y+z))=k*(D*((g+y*z).lcm (g*y+z))) := by
        rw [Nat.gcd_mul_lcm]
      _ = D*((g+y*z).lcm (g*y+z)*k) := by ring
      _ = D*(g*y*z+1) := by rw [← hk]
  have hgY := first_component_bound hg2 ho hfirst
  obtain ⟨hzB,hqB⟩ := scaled_bounds hg2 hy2 ho hgY hDl.le hkpos hp (by omega) hquot
  obtain ⟨m,hm⟩ := hDd
  have hDpos : 0 < D := Nat.gcd_pos_of_pos_left _ (by positivity)
  have hqLower := scaled_quotient_lower hg2 (by omega) (by omega) hkpos hgY hDl.le hzB hp he hquot
  have hquotExact := quotient_eq_of_interval (show 0 < k*y by positivity) hqLower (by
    nlinarith only [hqB])
  have hm2 : 2 ≤ m := by
    by_contra! h
    interval_cases m <;> simp_all
  have hy2sq : 2*D < y^2 := by
    have hm' := Nat.mul_le_mul_left D hm2
    have hsub : y^2-1 < y^2 := by
      have : 1 ≤ y^2 := by nlinarith
      omega
    nlinarith only [hm',hm,hsub]
  obtain ⟨hWpos,hGap⟩ := cofactor_gap_bound (show 0 < g by omega)
    (show 0 < y by omega) ho hq hquot hzB hqLower
  have hcof : (y^2-1)/D=m := by rw [hm, Nat.mul_div_cancel_left _ hDpos]
  have hQm := quotient_le_cofactor_product hy2 hq hm2 hm hWpos hGap
  have hDmul : D*m < y^2 := by omega
  have hqSquare := quotient_square_bound (by omega) (by omega) hDmul hqB hQm
  rw [← hcof] at hQm
  by_cases hko : k=1
  · subst k
    simp only [mul_one,one_mul] at hk hzB hqB hqLower hquotExact hGap hQm
    have hqB' : 2*q ≤ y+3 := by
      by_contra! h
      have hh := Nat.mul_le_mul_left y (show y+4 ≤ 2*q by omega)
      nlinarith only [hh,hy2sq,hqB]
    exact hOne g y z d q hg hy hgo hyo hzo ho hcr hd hdb hde hdc hdc'
      hq hquot hgy hgz hyz hfirst hsecond ⟨m,hm⟩ hDl hk.symm hzB hqLower hqB hquotExact hGap hQm hqSquare hqB'
  · have hThree : 3 ≤ k := by
      obtain ⟨j,hj⟩ := hkodd
      omega
    have hqB' : 6*q ≤ y+11 := by
      by_contra! h
      have hh := Nat.mul_le_mul_left y (show y+12 ≤ 6*q by omega)
      have hmul := Nat.mul_le_mul_left (y*(q-2)) hThree
      have hqsub : q-2+2=q := by omega
      have e3 : 3*y*(q-2)+6*y=3*y*q := by
        calc
          _ = 3*y*(q-2+2) := by ring
          _ = _ := by rw [hqsub]
      have ek : k*y*(q-2)+2*k*y=k*y*q := by
        calc
          _ = k*y*(q-2+2) := by ring
          _ = _ := by rw [hqsub]
      nlinarith only [hh,hmul,hy2sq,hqB,e3,ek]
    have hDlarge : 3*k*y < D := by
      have hh := Nat.mul_le_mul_left (k*y) hq
      nlinarith only [hh,hqB]
    exact hMany g y z d q k hg hy hgo hyo hzo ho hcr hd hdb hde hdc hdc'
      hq hquot hgy hgz hyz hfirst hsecond ⟨m,hm⟩ hDl hkodd hThree hk.symm hzB hqLower hqB hquotExact hGap hQm hqSquare hDlarge hqB'

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1


/-
# Step H1 of the reduction Arxiv.1601.03081.crystals_components_unique.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1

Write A = g + y z, B = g y + z and D = gcd(A, B). With lcm(A, B) = g y z + 1 we get
A = D r and B = q (r + 1) where g y z + 1 = B r. Put t = y (q - 1) - D, so 1 <= t < y and
y^2 - 1 = D m with m >= 2. Eliminating z and r gives a quadratic C2 g^2 - C1 g + C0 = 0 whose
leading coefficient is y^2 D E + q (t y + 1) with E = q m - y - t. If E > 0 the leading term is
too large, if E < 0 it is negative while C1 g > C0, and if E = 0 then m divides y and y^2 - 1,
so m = 1. All three cases are impossible. The core argument is proved for a general odd
cofactor k (here k = 1).
-/

namespace OMA.Helpers

theorem crystal_lower_g (g y z : ℤ) (hg : 2 ≤ g) (hy : 0 ≤ y) (ho : g*y ≤ z)
    (hdiv : g + y*z ∣ g*y*z+1) : y^2 < g := by
  have h1 : g + y*z ∣ g^2 - 1 := by
    have h2 : g + y*z ∣ g*(g + y*z) - (g*y*z+1) := dvd_sub (dvd_mul_left _ _) hdiv
    have h3 : g*(g + y*z) - (g*y*z+1) = g^2 - 1 := by ring
    rwa [h3] at h2
  have h4 : g + y*z ≤ g^2 - 1 := Int.le_of_dvd (by nlinarith) h1
  have h5 : g*y^2 ≤ y*z := by nlinarith [mul_le_mul_of_nonneg_left ho hy]
  by_contra! h6
  nlinarith [mul_le_mul_of_nonneg_left h6 (by omega : (0:ℤ) ≤ g)]

theorem crystal_basic (y q k t D : ℤ) (hk : 1 ≤ k) (hy : 33 ≤ y) (hq : 5 ≤ q)
    (ht1 : 1 ≤ t) (htk : t < k*y) (htq : (q-3)*t < k*y) (hD : D = k*y*(q-1)-t) :
    33 ≤ k*y ∧ k*y*(q-2) < D ∧ D < k*q*y ∧ 3*(k*y) < D ∧ q*t < 4*(k*y) := by
  have hky : 33 ≤ k*y := by nlinarith
  have hDlo : k*y*(q-2) < D := by rw [hD]; linarith
  have hDhi : D < k*q*y := by rw [hD]; linarith
  have hq2 : 3*(k*y) ≤ k*y*(q-2) := by nlinarith
  have hqt : q*t < 4*(k*y) := by linarith
  exact ⟨hky, hDlo, hDhi, by linarith, hqt⟩

theorem crystal_C0_pos (y q k t D : ℤ) (hq : 5 ≤ q) (ht1 : 1 ≤ t) (htk : t < k*y)
    (hky : 33 ≤ k*y) (hD3 : 3*(k*y) < D) : (k*y+t)^2 < k*q^2*y*D := by
  have h1 : (k*y+t)^2 < 4*(k*y)^2 := by nlinarith
  have hq2 : 25 ≤ q^2 := by nlinarith
  have h6 : 25*(k*y) ≤ q^2*D := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : (0:ℤ) ≤ k*y)
  have h8 : k*q^2*y*D = (k*y)*(q^2*D) := by ring
  nlinarith

theorem crystal_neg_case (g y q k t D E C0 C1 C2 : ℤ) (hk : 1 ≤ k) (hy : 33 ≤ y)
    (hq : 5 ≤ q) (hg : y^2 < g) (h3k : 3*k < y) (hqy : q ≤ y) (ht1 : 1 ≤ t)
    (htk : t < k*y) (htq : (q-3)*t < k*y) (hD : D = k*y*(q-1)-t)
    (hC2 : C2 = y^2*D*E + k*q*(t*y+k))
    (hC1 : C1 = q*(k^2*q*y^3 - (q-1)*k*t*y^2 + t^2*y - (2*q-1)*k^2*y + k*t))
    (hC0 : C0 = k*q^2*y*D - (k*y+t)^2)
    (hT : C2*g^2 - C1*g + C0 = 0) (hneg : E < 0) : False := by
  obtain ⟨hky, hDlo, hDhi, hD3, hqt⟩ := crystal_basic y q k t D hk hy hq ht1 htk htq hD
  have hgpos : 0 < g := by nlinarith
  have hy0 : 0 < y := by linarith
  have hk0 : 0 < k := by linarith
  have hDpos : 0 < D := by linarith
  have hyD : 0 < y^2*D := by positivity
  have hE1 : y^2*D*E ≤ y^2*D*(-1) := mul_le_mul_of_nonneg_left (by omega) hyD.le
  have hsmall : k*q*(t*y+k) < y^2*D := by
    have h1 : k*q*(t*y+k) = (q*t)*(k*y) + k^2*q := by ring
    have h2 : (q*t)*(k*y) < 4*(k*y)*(k*y) := by
      have := mul_lt_mul_of_pos_right hqt (by linarith : (0:ℤ) < k*y)
      linarith
    have h3 : k^2*q ≤ k^2*y := mul_le_mul_of_nonneg_left hqy (by positivity)
    have h4 : k^2*y ≤ (k*y)*(k*y) := by nlinarith
    have h5 : 5*((k*y)*(k*y)) ≤ y^2*(3*(k*y)) := by nlinarith
    have h6 : y^2*(3*(k*y)) < y^2*D := mul_lt_mul_of_pos_left hD3 (by positivity)
    linarith
  have hC2neg : C2 < 0 := by rw [hC2]; linarith
  have hg2 : 0 < g^2 := pow_pos hgpos 2
  have hC1g : C1*g < C0 := by linarith [mul_neg_of_neg_of_pos hC2neg hg2]
  have hsq : 0 < (k*y+t)^2 := pow_pos (by linarith) 2
  have hC0hi : C0 < k*q^2*y*D := by rw [hC0]; linarith
  have hC0hi2 : k*q^2*y*D ≤ k*q^2*y*(k*q*y) :=
    mul_le_mul_of_nonneg_left hDhi.le (by positivity)
  have hinner : k^2*y^3 ≤
      k^2*q*y^3 - (q-1)*k*t*y^2 + t^2*y - (2*q-1)*k^2*y + k*t := by
    have h1 : (q-1)*t < 3*(k*y) := by linarith
    have h2 : (q-1)*k*t*y^2 ≤ 3*k^2*y^3 := by
      have := mul_le_mul_of_nonneg_left h1.le (by positivity : (0:ℤ) ≤ k*y^2)
      have e1 : k*y^2*((q-1)*t) = (q-1)*k*t*y^2 := by ring
      have e2 : k*y^2*(3*(k*y)) = 3*k^2*y^3 := by ring
      linarith
    have h3 : (2*q-1)*k^2*y ≤ 2*k^2*y^2 := by
      have h31 : (2*q-1) ≤ 2*y := by linarith
      have := mul_le_mul_of_nonneg_right h31 (by positivity : (0:ℤ) ≤ k^2*y)
      have e1 : 2*y*(k^2*y) = 2*k^2*y^2 := by ring
      linarith
    have h4 : 0 ≤ t^2*y := by positivity
    have h5 : 0 ≤ k*t := by positivity
    have h6 : 3*k^2*y^3 + 2*k^2*y^2 + k^2*y^3 ≤ k^2*q*y^3 := by
      have h61 : 0 ≤ k^2*y^2 := by positivity
      have h62 : k^2*y^2*2 ≤ k^2*y^2*y := mul_le_mul_of_nonneg_left (by linarith) h61
      have h63 : 5*(k^2*y^2*y) ≤ q*(k^2*y^2*y) :=
        mul_le_mul_of_nonneg_right hq (by positivity)
      have e1 : k^2*y^2*y = k^2*y^3 := by ring
      have e2 : q*(k^2*y^2*y) = k^2*q*y^3 := by ring
      linarith
    linarith
  have hC1lo : q*(k^2*y^3) ≤ C1 := by
    rw [hC1]; exact mul_le_mul_of_nonneg_left hinner (by linarith)
  have hC1g2 : q*(k^2*y^3)*g ≤ C1*g := mul_le_mul_of_nonneg_right hC1lo hgpos.le
  have hfin : k*q^2*y*(k*q*y) ≤ q*(k^2*y^3)*g := by
    have h1 : q^2 ≤ y*g := by nlinarith
    have h2 : 0 ≤ q*k^2*y^2 := by positivity
    have := mul_le_mul_of_nonneg_left h1 h2
    have e1 : q*k^2*y^2*q^2 = k*q^2*y*(k*q*y) := by ring
    have e2 : q*k^2*y^2*(y*g) = q*(k^2*y^3)*g := by ring
    linarith
  linarith

theorem crystal_pos_case (g y q k t D E C0 C1 C2 : ℤ) (hk : 1 ≤ k) (hy : 33 ≤ y)
    (hq : 5 ≤ q) (hg : y^2 < g) (h3k : 3*k < y) (hqy : q ≤ y) (ht1 : 1 ≤ t)
    (htk : t < k*y) (htq : (q-3)*t < k*y) (hD : D = k*y*(q-1)-t)
    (hC2 : C2 = y^2*D*E + k*q*(t*y+k))
    (hC1 : C1 = q*(k^2*q*y^3 - (q-1)*k*t*y^2 + t^2*y - (2*q-1)*k^2*y + k*t))
    (hC0 : C0 = k*q^2*y*D - (k*y+t)^2)
    (hT : C2*g^2 - C1*g + C0 = 0) (hpos : 0 < E) : False := by
  obtain ⟨hky, hDlo, hDhi, hD3, hqt⟩ := crystal_basic y q k t D hk hy hq ht1 htk htq hD
  have hgpos : 0 < g := by nlinarith
  have hy0 : 0 < y := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hDpos : 0 < D := by linarith
  have hyD : 0 < y^2*D := by positivity
  have hC0pos : 0 < C0 := by
    have := crystal_C0_pos y q k t D hq ht1 htk hky hD3
    rw [hC0]; linarith
  have hC2lo : y^2*D ≤ C2 := by
    rw [hC2]
    have h1 : y^2*D*1 ≤ y^2*D*E := mul_le_mul_of_nonneg_left (by omega) hyD.le
    have h2 : 0 ≤ k*q*(t*y+k) := by
      have : 0 ≤ t*y+k := by positivity
      have : 0 ≤ q := by linarith
      positivity
    linarith
  have hinner : k^2*q*y^3 - (q-1)*k*t*y^2 + t^2*y - (2*q-1)*k^2*y + k*t ≤
      (q+2)*k^2*y^3 := by
    have h1 : t^2 ≤ (k*y)^2 := by nlinarith
    have h2 : t^2*y ≤ (k*y)^2*y := mul_le_mul_of_nonneg_right h1 hy0.le
    have h3 : k*t ≤ k*(k*y) := mul_le_mul_of_nonneg_left htk.le hk0
    have h3' : k*(k*y) ≤ k^2*y^3 := by
      have : k^2*y*1 ≤ k^2*y*(y^2) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      have e1 : k*(k*y) = k^2*y*1 := by ring
      have e2 : k^2*y*(y^2) = k^2*y^3 := by ring
      linarith
    have h4 : 0 ≤ (q-1)*k*t*y^2 := by
      have : 0 ≤ q-1 := by linarith
      positivity
    have h5 : 0 ≤ (2*q-1)*k^2*y := by
      have : 0 ≤ 2*q-1 := by linarith
      positivity
    have e1 : (k*y)^2*y = k^2*y^3 := by ring
    have e2 : (q+2)*k^2*y^3 = k^2*q*y^3 + 2*(k^2*y^3) := by ring
    linarith
  have hC1hi : C1 ≤ q*((q+2)*k^2*y^3) := by
    rw [hC1]; exact mul_le_mul_of_nonneg_left hinner (by linarith)
  have hC2g : C2*g < C1 := by
    have h1 : 0 < g*(C1 - C2*g) := by
      have e : g*(C1 - C2*g) = C0 := by linear_combination -hT
      linarith
    have h2 := pos_of_mul_pos_right h1 hgpos.le
    linarith
  have hyDg : y^2*D*g ≤ C2*g := mul_le_mul_of_nonneg_right hC2lo hgpos.le
  have h5 : (q+7)*k < g := by nlinarith
  have h6 : q*(q+2) ≤ (q-2)*(q+7) := by nlinarith
  have h7 : q*(q+2)*k < (q-2)*g := by
    have h8 := mul_le_mul_of_nonneg_right h6 hk0
    have h9 := mul_lt_mul_of_pos_left h5 (by linarith : (0:ℤ) < q-2)
    have e1 : (q-2)*(q+7)*k = (q-2)*((q+7)*k) := by ring
    linarith
  have hA1 : 0 < y^2*g*(D - k*y*(q-2)) := by
    have : 0 < D - k*y*(q-2) := by linarith
    positivity
  have hA2 : 0 < k*y^3*((q-2)*g - q*(q+2)*k) := by
    have : 0 < (q-2)*g - q*(q+2)*k := by linarith
    have : 0 < k := by linarith
    positivity
  have e1 : y^2*g*(D - k*y*(q-2)) + k*y^3*((q-2)*g - q*(q+2)*k)
      = y^2*D*g - q*((q+2)*k^2*y^3) := by ring
  linarith

theorem crystal_core (g y z q k t m r : ℤ) (hk : 1 ≤ k) (hy : 33 ≤ y) (hq : 5 ≤ q)
    (hg : y^2 < g) (h3k : 3*k < y) (hqy : q ≤ y) (ht1 : 1 ≤ t) (htk : t < k*y)
    (htq : (q-3)*t < k*y) (hm2 : 2 ≤ m)
    (hm : y^2 - 1 = (k*y*(q-1)-t)*m)
    (hkA : k*(g+y*z) = (k*y*(q-1)-t)*r)
    (hB : g*y + z = q*(r+1))
    (hG2 : k*(g+y*z)*(g*y+z) = (k*y*(q-1)-t)*(g*y*z+1)) : False := by
  have hG1 : z*(k*y+t) = g*((k*y*(q-1)-t)*y - q*k) - q*(k*y*(q-1)-t) := by
    linear_combination q*hkA - (k*y*(q-1)-t)*hB
  have hPk : k^2*y^2 - k*(q-2)*t*y + t^2 - k^2*q =
      (k*y*(q-1)-t)*(k^2*q*m - k*y - t) := by
    linear_combination k^2*q*hm
  obtain ⟨D, hD⟩ : ∃ D, D = k*y*(q-1)-t := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = k^2*q*m - k*y - t := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = y^2*D*E + k*q*(t*y+k) := ⟨_, rfl⟩
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 =
      q*(k^2*q*y^3 - (q-1)*k*t*y^2 + t^2*y - (2*q-1)*k^2*y + k*t) := ⟨_, rfl⟩
  obtain ⟨C0, hC0⟩ : ∃ C0, C0 = k*q^2*y*D - (k*y+t)^2 := ⟨_, rfl⟩
  have hDT : D*(C2*g^2 - C1*g + C0) = 0 := by
    rw [hC2, hC1, hC0, hE, hD]
    linear_combination (k*y+t)^2*hG2
      - (k*y*(z*(k*y+t) + (g*((k*y*(q-1)-t)*y - q*k) - q*(k*y*(q-1)-t)))
          + g*(k*y^2+k-(k*y*(q-1)-t)*y)*(k*y+t))*hG1
      - (k*y*(q-1)-t)*y^2*g^2*hPk
  obtain ⟨hky, hDlo, hDhi, hD3, hqt⟩ := crystal_basic y q k t D hk hy hq ht1 htk htq hD
  have hT : C2*g^2 - C1*g + C0 = 0 := by
    rcases mul_eq_zero.mp hDT with h | h
    · linarith
    · exact h
  rcases lt_trichotomy E 0 with hneg | hzero | hpos
  · exact crystal_neg_case g y q k t D E C0 C1 C2 hk hy hq hg h3k hqy ht1 htk htq hD
      hC2 hC1 hC0 hT hneg
  · have hI1 : k*g*D*m = k*y*q*(r+1) - D*r := by
      rw [hD]; linear_combination (-k*g)*hm + k*y*hB - hkA
    have hgoal0 : k*q*(k*g*(y-k*m)*m - y - k*m*r) = 0 := by
      rw [hE] at hzero
      rw [hD] at hI1
      linear_combination hI1 - (g*k*m + r)*hzero
    have hkq : k*q ≠ 0 := by positivity
    have h0 : k*g*(y-k*m)*m - y - k*m*r = 0 := by
      rcases mul_eq_zero.mp hgoal0 with h | h
      · exact absurd h hkq
      · exact h
    have hmy : m ∣ y := ⟨k*g*(y-k*m) - k*r, by linear_combination -h0⟩
    have hmy2 : m ∣ y^2 - 1 := ⟨D, by rw [hm, hD]; ring⟩
    have hm1 : m ∣ 1 := by
      have h1 : m ∣ y*y := Dvd.dvd.mul_left hmy y
      have h2 := dvd_sub h1 hmy2
      have h3 : y*y - (y^2-1) = 1 := by ring
      rwa [h3] at h2
    have := Int.le_of_dvd one_pos hm1
    omega
  · exact crystal_pos_case g y q k t D E C0 C1 C2 hk hy hq hg h3k hqy ht1 htk htq hD
      hC2 hC1 hC0 hT hpos

end OMA.Helpers

open OMA.Helpers in
theorem OMA.closed_composition_h1 : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro g y z d q hg hy _ _ _ ho _ _ _ _ _ _ hq hquot _ _ _ hfirst hsecond
  intro D hDd hDl hlcm _ hlo hhi _ hgap _ _ hqy
  have hgcd : D * (g*y*z+1) = (g+y*z)*(g*y+z) := by
    rw [← hlcm]; exact Nat.gcd_mul_lcm _ _
  obtain ⟨r, hr⟩ := hsecond
  have hBpos : 0 < g*y+z := by positivity
  have hA : g + y*z = D*r := by
    apply Nat.eq_of_mul_eq_mul_right hBpos
    rw [← hgcd, hr]; ring
  have hBq : g*y+z = q*(r+1) := by
    apply Nat.eq_of_mul_eq_mul_left hBpos
    have h1 : (g*y+1)*(z+1) = (g*y*z+1) + (g*y+z) := by ring
    calc (g*y+z)*(g*y+z) = (g*y+z)^2 := by ring
      _ = q*((g*y+1)*(z+1)) := hquot
      _ = (g*y+z)*(q*(r+1)) := by rw [h1, hr]; ring
  obtain ⟨m, hm⟩ := hDd
  have hy2 : 1089 ≤ y^2 := by nlinarith
  have hm2 : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m
      · rw [mul_zero] at hm; omega
      · rw [mul_one] at hm; omega
    · exact h
  have hq1 : 1 ≤ q := by omega
  have hq3 : 3 ≤ q := by omega
  have hyq : y*(q-1) + y = y*q := by
    rw [← Nat.mul_succ]; congr 1; omega
  have hle : D ≤ y*(q-1) := by omega
  have hgapZ : ((q:ℤ)-3)*((y:ℤ)*((q:ℤ)-1) - D) < y := by
    have h := (Nat.cast_lt (α := ℤ)).mpr hgap
    push_cast [Nat.cast_sub hle, Nat.cast_sub hq1, Nat.cast_sub hq3] at h
    exact h
  have hmZ : (y:ℤ)^2 - 1 = (D:ℤ)*m := by
    have h := congrArg (fun n : ℕ => (n:ℤ)) hm
    push_cast [Nat.cast_sub (by omega : 1 ≤ y^2)] at h
    exact h
  have hAZ : (g:ℤ) + y*z = (D:ℤ)*r := by exact_mod_cast hA
  have hBZ : (g:ℤ)*y + z = (q:ℤ)*(r+1) := by exact_mod_cast hBq
  have hgcdZ : (D:ℤ)*(g*y*z+1) = ((g:ℤ)+y*z)*(g*y+z) := by exact_mod_cast hgcd
  have hloZ : (D:ℤ) + y < y*q := by exact_mod_cast hlo
  have hhiZ : (y:ℤ)*q < D + 2*y := by exact_mod_cast hhi
  have hfirstZ : (g:ℤ) + y*z ∣ g*y*z+1 := by exact_mod_cast hfirst
  have hgy : (y:ℤ)^2 < g :=
    crystal_lower_g g y z (by exact_mod_cast hg) (by positivity) (by exact_mod_cast ho) hfirstZ
  exact crystal_core g y z q 1 ((y:ℤ)*((q:ℤ)-1) - D) m r le_rfl (by exact_mod_cast hy)
    (by exact_mod_cast hq) hgy (by push_cast; omega) (by push_cast; omega)
    (by linarith) (by linarith) (by linarith) (by exact_mod_cast hm2)
    (by linear_combination hmZ) (by linear_combination hAZ) hBZ
    (by linear_combination -hgcdZ)


/-
# Step H2 of the reduction Arxiv.1601.03081.crystals_components_unique.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1

Write A = g + y z, B = g y + z and D = gcd(A, B). With lcm(A, B) k = g y z + 1 we get
k A = D r and B = q (r + 1) where g y z + 1 = B r. Put t = k y (q - 1) - D, so 1 <= t < k y and
y^2 - 1 = D m with m >= 2. Eliminating z and r gives a quadratic C2 g^2 - C1 g + C0 = 0 whose
leading coefficient is y^2 D E + k q (t y + k) with E = k^2 q m - k y - t. If E > 0 the leading
term is too large, if E < 0 it is negative while C1 g > C0, and if E = 0 then m divides y and
y^2 - 1, so m = 1. All three cases are impossible.
-/


open OMA.Helpers in
theorem OMA.closed_composition_h2 : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro g y z d q k hg hy _ _ _ ho _ _ _ _ _ _ hq hquot _ _ _ hfirst hsecond
  intro D hDd hDl _ hk3 hlcm _ hlo hhi _ hgap _ _ hDlarge hqy
  have hgcd : D * (g*y*z+1) = k*((g+y*z)*(g*y+z)) := by
    rw [← hlcm, ← mul_assoc, Nat.gcd_mul_lcm]; ring
  obtain ⟨r, hr⟩ := hsecond
  have hBpos : 0 < g*y+z := by positivity
  have hA : k*(g + y*z) = D*r := by
    apply Nat.eq_of_mul_eq_mul_right hBpos
    calc k*(g + y*z)*(g*y+z) = k*((g+y*z)*(g*y+z)) := by ring
      _ = D*(g*y*z+1) := hgcd.symm
      _ = D*r*(g*y+z) := by rw [hr]; ring
  have hBq : g*y+z = q*(r+1) := by
    apply Nat.eq_of_mul_eq_mul_left hBpos
    have h1 : (g*y+1)*(z+1) = (g*y*z+1) + (g*y+z) := by ring
    calc (g*y+z)*(g*y+z) = (g*y+z)^2 := by ring
      _ = q*((g*y+1)*(z+1)) := hquot
      _ = (g*y+z)*(q*(r+1)) := by rw [h1, hr]; ring
  obtain ⟨m, hm⟩ := hDd
  have hy2 : 1089 ≤ y^2 := by nlinarith
  have hm2 : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m
      · rw [mul_zero] at hm; omega
      · rw [mul_one] at hm; omega
    · exact h
  have hq1 : 1 ≤ q := by omega
  have hq3 : 3 ≤ q := by omega
  have h3k : 3*k < y := by
    have h1 : 3*k*y < y*y := by
      have : y^2 = y*y := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right h1
  have hyq : k*y*(q-1) + k*y = k*y*q := by
    rw [← Nat.mul_succ]; congr 1; omega
  have hle : D ≤ k*y*(q-1) := by omega
  have hgapZ : ((q:ℤ)-3)*((k:ℤ)*y*((q:ℤ)-1) - D) < k*y := by
    have h := (Nat.cast_lt (α := ℤ)).mpr hgap
    push_cast [Nat.cast_sub hle, Nat.cast_sub hq1, Nat.cast_sub hq3] at h
    exact h
  have hmZ : (y:ℤ)^2 - 1 = (D:ℤ)*m := by
    have h := congrArg (fun n : ℕ => (n:ℤ)) hm
    push_cast [Nat.cast_sub (by omega : 1 ≤ y^2)] at h
    exact h
  have hAZ : (k:ℤ)*(g + y*z) = (D:ℤ)*r := by exact_mod_cast hA
  have hBZ : (g:ℤ)*y + z = (q:ℤ)*(r+1) := by exact_mod_cast hBq
  have hgcdZ : (D:ℤ)*(g*y*z+1) = (k:ℤ)*(((g:ℤ)+y*z)*(g*y+z)) := by exact_mod_cast hgcd
  have hloZ : (D:ℤ) + k*y < k*y*q := by exact_mod_cast hlo
  have hhiZ : (k:ℤ)*y*q < D + 2*k*y := by exact_mod_cast hhi
  have hfirstZ : (g:ℤ) + y*z ∣ g*y*z+1 := by exact_mod_cast hfirst
  have hgy : (y:ℤ)^2 < g :=
    crystal_lower_g g y z (by exact_mod_cast hg) (by positivity) (by exact_mod_cast ho) hfirstZ
  exact crystal_core g y z q k ((k:ℤ)*y*((q:ℤ)-1) - D) m r (by exact_mod_cast (by omega : 1 ≤ k))
    (by exact_mod_cast hy) (by exact_mod_cast hq) hgy (by exact_mod_cast h3k)
    (by exact_mod_cast (by omega : q ≤ y))
    (by linarith) (by linarith) (by linarith) (by exact_mod_cast hm2)
    (by linear_combination hmZ) (by linear_combination hAZ) hBZ
    (by linear_combination -hgcdZ)


theorem h2_proved : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  exact OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.main OMA.closed_composition_h1 OMA.closed_composition_h2

theorem sol_H2 :
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1.main h1_proved h2_proved



theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1.H1 :=
  OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1.main sol_H1 sol_H2
