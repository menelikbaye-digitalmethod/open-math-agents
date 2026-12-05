import OMAReductions.R_oeis_a401194_R1
import Mathlib

open OMA.S_oeis_a401194

namespace OMA.OeisA401194H2

private theorem cast_ne_zero_of_pos_of_lt {p a : ℕ} (ha : 0 < a) (hap : a < p) :
    (a : ZMod p) ≠ 0 :=
  fun h => (Nat.not_dvd_of_pos_of_lt ha hap) ((ZMod.natCast_eq_zero_iff a p).mp h)

/-- The pigeonhole argument on a square of side \(\lfloor\sqrt p\rfloor+1\)
gives a modular solution with both squared coordinates below \(p\). -/
private theorem short_square_relation {p : ℕ} [Fact p.Prime] {d : ZMod p}
    (hd : d ≠ 0) (hs : IsSquare d) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x^2 < p ∧ y^2 < p ∧
      (x : ZMod p)^2 = d * (y : ZMod p)^2 := by
  obtain ⟨r, hr⟩ := hs
  let B := Fin (p.sqrt + 1) × Fin (p.sqrt + 1)
  let F : B → ZMod p := fun u => u.1.val + r * u.2.val
  have hc : Fintype.card (ZMod p) < Fintype.card B := by
    simpa [B, ZMod.card] using Nat.lt_succ_sqrt p
  obtain ⟨u, v, huv, he⟩ := Fintype.exists_ne_map_eq_of_card_lt F hc
  let i : ℤ := (u.1.val : ℤ) - v.1.val
  let j : ℤ := (u.2.val : ℤ) - v.2.val
  have hne : ¬ (i = 0 ∧ j = 0) := by
    rintro ⟨hi, hj⟩
    apply huv
    apply Prod.ext <;> apply Fin.ext
    · dsimp [i] at hi
      omega
    · dsimp [j] at hj
      omega
  have hsqrt : p.sqrt^2 < p := by
    refine lt_of_le_of_ne (Nat.le_sqrt'.mp le_rfl) ?_
    intro h
    exact (Fact.out : p.Prime).not_isSquare ⟨p.sqrt, by simpa [pow_two] using h.symm⟩
  have hi : i.natAbs^2 < p := by
    apply lt_of_le_of_lt (Nat.pow_le_pow_left ?_ 2) hsqrt
    exact Int.natAbs_coe_sub_coe_le_of_le (by have := u.1.isLt; omega)
      (by have := v.1.isLt; omega)
  have hj : j.natAbs^2 < p := by
    apply lt_of_le_of_lt (Nat.pow_le_pow_left ?_ 2) hsqrt
    exact Int.natAbs_coe_sub_coe_le_of_le (by have := u.2.isLt; omega)
      (by have := v.2.isLt; omega)
  have hlin : (i : ZMod p) = -r * (j : ZMod p) := by
    dsimp [F] at he
    push_cast [i, j]
    linear_combination he
  have hcast (z : ℤ) : (z.natAbs : ZMod p)^2 = (z : ZMod p)^2 := by
    simpa only [Int.cast_pow, Int.cast_natCast] using
      congrArg (fun t : ℤ => (t : ZMod p)) (show (z.natAbs : ℤ)^2 = z^2 by simp)
  have hmod : (i.natAbs : ZMod p)^2 = d * (j.natAbs : ZMod p)^2 := by
    rw [hcast, hcast, hlin, hr]
    ring
  have hib : i.natAbs < p := by nlinarith [Nat.le_mul_self i.natAbs]
  have hjb : j.natAbs < p := by nlinarith [Nat.le_mul_self j.natAbs]
  refine ⟨i.natAbs, j.natAbs, ?_, ?_, hi, hj, hmod⟩
  · by_contra! h
    have hz : i.natAbs = 0 := by omega
    rw [hz, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0)] at hmod
    have hj0 : (j.natAbs : ZMod p) = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
      ((mul_eq_zero.mp hmod.symm).resolve_left hd)
    exact hne ⟨by omega, by
      by_contra h'
      exact cast_ne_zero_of_pos_of_lt (by omega) hjb hj0⟩
  · by_contra! h
    have hz : j.natAbs = 0 := by omega
    rw [hz, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hmod
    have hi0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hmod
    exact hne ⟨by
      by_contra h'
      exact cast_ne_zero_of_pos_of_lt (by omega) hib hi0, by omega⟩

private theorem attained_of_pair {n u v a : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hu' : u ≤ n) (hv' : v ≤ n) (h : n*u*v*(n+u+v) = a^2) : Attained n := by
  rcases le_total u v with hle | hle
  · exact ⟨v, u, a, hu, hle, hv', by
      simpa only [mul_right_comm n, add_right_comm n] using h⟩
  · exact ⟨u, v, a, hv, hle, hu', h⟩

/-- A short solution to the norm equation in \(\mathbb Z[\sqrt 2]\) gives a triangle
with one tangent length \(p\). -/
private theorem attained_of_seven_mod_eight {p : ℕ} (hp : p.Prime)
    (hclass : p % 8 = 7) : Attained (2*p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (cast_ne_zero_of_pos_of_lt (p := p) (a := 2) (by decide) (by omega))
  obtain ⟨x, y, hx, hy, hx', hy', he⟩ :=
    short_square_relation h2 ((ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inr hclass))
  have hd : (p : ℤ) ∣ (x : ℤ)^2 - 2*(y : ℤ)^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact sub_eq_zero.mpr he
  obtain ⟨a, ha⟩ := hd
  have hp0 : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have hxz : (x : ℤ)^2 < p := by exact_mod_cast hx'
  have hyz : (y : ℤ)^2 < p := by exact_mod_cast hy'
  have hab : -2 < a ∧ a < 1 := by
    constructor
    · by_contra! h
      nlinarith [mul_le_mul_of_nonneg_left h hp0.le, sq_nonneg (x : ℤ)]
    · by_contra! h
      nlinarith [mul_le_mul_of_nonneg_left h hp0.le, sq_nonneg (y : ℤ)]
  have ha0 : a ≠ 0 := by
    rintro rfl
    have heq : (x : ℚ)^2 = 2*(y : ℚ)^2 := by
      exact_mod_cast (show (x : ℤ)^2 = 2*(y : ℤ)^2 by linarith)
    have hsq : IsSquare (2 : ℚ) := by
      refine ⟨(x : ℚ)/(y : ℚ), ?_⟩
      field_simp [show (y : ℚ) ≠ 0 by positivity]
      nlinarith only [heq]
    norm_num at hsq
  have hform : 2*y^2 = p+x^2 := by
    have ha' : a = -1 := by omega
    exact_mod_cast (show 2*(y : ℤ)^2 = p+(x : ℤ)^2 by rw [ha'] at ha; linarith)
  by_cases h : 3*x^2 ≤ 2*p
  · refine attained_of_pair (u := p) (v := 3*x^2) (a := 6*p*x*y)
      hp.pos (by positivity) (by omega) h ?_
    calc
      _ = 2*p*p*(3*x^2)*(3*(p+x^2)) := by ring
      _ = _ := by rw [← hform]; ring
  · have hxy : x < y := by
      by_contra! hle
      have := Nat.pow_le_pow_left hle 2
      omega
    let z := y - x
    have hz : y = x + z := by dsimp [z]; omega
    have hzpos : 0 < z := by omega
    have hdiff : x^2 + z^2 ≤ y^2 := by rw [hz]; nlinarith [Nat.zero_le (x*z)]
    have hb : 6*z^2 ≤ 2*p := by omega
    -- Multiplying by the unit \(-1+\sqrt 2\) changes the sign of the norm.
    have hform' : (y+z)^2 = p+2*z^2 := by
      rw [hz] at hform ⊢
      nlinarith only [hform]
    refine attained_of_pair (u := p) (v := 6*z^2) (a := 6*p*z*(y+z))
      hp.pos (by positivity) (by omega) hb ?_
    calc
      _ = 2*p*p*(6*z^2)*(3*(p+2*z^2)) := by ring
      _ = _ := by rw [← hform']; ring

private theorem two_nonsquare {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) :
    ¬ IsSquare (2 : ZMod p) := by
  rw [ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)]
  omega

private theorem legendre_neg_six {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) :
    legendreSym p (-6) = -legendreSym 3 p := by
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 1 := by omega
  have h2 : legendreSym p 2 = -1 := by
    apply (legendreSym.eq_neg_one_iff' p (a := 2)).mpr
    simpa only [Nat.cast_ofNat] using two_nonsquare hp8
  have h3 : legendreSym p (-3) = legendreSym 3 p := by
    rw [legendreSym.at_neg hp2, ZMod.χ₄_nat_one_mod_four hp4, one_mul]
    exact (legendreSym.quadratic_reciprocity_one_mod_four hp4 (by decide : 3 ≠ 2)).symm
  rw [show (-6 : ℤ) = 2*(-3) by norm_num, legendreSym.mul, h2, h3, neg_one_mul]

private theorem legendre_three_of_mod {p r : ℕ} (h : p % 3 = r) :
    legendreSym 3 p = legendreSym 3 r := by
  rw [legendreSym.mod 3 (p : ℤ)]
  exact congrArg (legendreSym 3) (by exact_mod_cast h)

private theorem attained_of_sum {p u v w : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hs : u+v = p) (he : 6*u*v = w^2) : Attained (2*p) := by
  refine attained_of_pair (a := p*w) hu hv (by omega) (by omega) ?_
  calc
    _ = p^2*(6*u*v) := by rw [Nat.add_assoc, hs]; ring
    _ = _ := by rw [he]; ring

private theorem attained_of_two_three {p x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : 2*x^2+3*y^2 = p) : Attained (2*p) :=
  attained_of_sum (w := 6*x*y) (by positivity) (by positivity) h (by ring)

private theorem attained_of_one_six {p x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : x^2+6*y^2 = p) : Attained (2*p) :=
  attained_of_sum (w := 6*x*y) (by positivity) (by positivity) h (by ring)

/-- The form \(2x^2+3y^2\) first produces a multiple of \(p\) below \(5p\).
Dividing out its multiplier gives one of \(2x^2+3y^2\) and \(x^2+6y^2\). -/
private theorem attained_of_five_mod_twenty_four {p : ℕ} (hp : p.Prime)
    (hclass : p % 24 = 5) : Attained (2*p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (cast_ne_zero_of_pos_of_lt (p := p) (a := 2) (by decide) (by omega))
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast (cast_ne_zero_of_pos_of_lt (p := p) (a := 3) (by decide) (by omega))
  have h6 : (-6 : ZMod p) ≠ 0 := by
    rw [show (-6 : ZMod p) = -(2*3) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero h2 h3)
  have hleg : legendreSym p (-6) = 1 := by
    rw [legendre_neg_six (by omega : p % 8 = 5), legendre_three_of_mod (by omega : p % 3 = 2)]
    have hh : legendreSym 3 2 = -1 :=
      (legendreSym.eq_neg_one_iff' 3 (a := 2)).mpr (by decide)
    simp only [Nat.cast_ofNat]
    rw [hh]
    decide
  have hs : IsSquare (-6 : ZMod p) := by
    simpa using (legendreSym.eq_one_iff p (a := -6) (by simpa using h6)).mp hleg
  have hc : (-6 : ZMod p)/(2 : ZMod p)^2 ≠ 0 := div_ne_zero h6 (pow_ne_zero _ h2)
  have hsq2 : IsSquare ((2 : ZMod p)^2) := ⟨2, pow_two _⟩
  obtain ⟨x, y, hx, hy, hx', hy', he⟩ := short_square_relation hc (hs.div hsq2)
  have hmod : 2*(x : ZMod p)^2 + 3*(y : ZMod p)^2 = 0 := by
    field_simp [h2] at he
    apply mul_left_cancel₀ h2 (b := 2*(x : ZMod p)^2 + 3*(y : ZMod p)^2) (c := 0)
    linear_combination he
  have hd : p ∣ 2*x^2 + 3*y^2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hmod
  obtain ⟨a, ha⟩ := hd
  have ha0 : 0 < a := by
    by_contra! h
    have hz : a = 0 := by omega
    have : 0 < 2*x^2+3*y^2 := by positivity
    simp [hz] at ha
    omega
  have ha5 : a < 5 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    nlinarith only [ha, this, hx', hy']
  have hye (h : a = 2 ∨ a = 4) : 2 ∣ y := by
    apply Nat.prime_two.dvd_of_dvd_pow (n := 2)
    rcases h with h | h <;> rw [h] at ha <;> omega
  interval_cases a
  · exact attained_of_two_three hx hy (by simpa using ha)
  · obtain ⟨b, hb⟩ := hye (Or.inl rfl)
    rw [hb] at ha
    exact attained_of_one_six hx (by omega : 0 < b) (by nlinarith only [ha])
  · have hxd : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow (n := 2) (by omega)
    obtain ⟨b, hb⟩ := hxd
    rw [hb] at ha
    exact attained_of_one_six hy (by omega : 0 < b) (by nlinarith only [ha])
  · obtain ⟨b, hb⟩ := hye (Or.inr rfl)
    rw [hb, show 3*(2*b)^2 = 12*b^2 by ring] at ha
    have hxd : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (n := 2) (by omega)
    obtain ⟨c, hc⟩ := hxd
    rw [hc] at ha
    exact attained_of_two_three (by omega : 0 < c) (by omega : 0 < b) (by nlinarith only [ha])

private theorem isSquare_of_sq_eq_mul_sq {p : ℕ} [Fact p.Prime] {w u d : ZMod p}
    (hu : u ≠ 0) (h : w^2 = d*u^2) : IsSquare d := by
  refine ⟨w/u, ?_⟩
  rw [← pow_two, div_pow, h, mul_div_cancel_right₀ _ (pow_ne_zero _ hu)]

private theorem three_dvd_of_neg_sq {u w : ℕ}
    (h : (w : ZMod 3)^2 = -(u : ZMod 3)^2) : 3 ∣ u := by
  apply (ZMod.natCast_eq_zero_iff u 3).mp
  by_contra hn
  exact (ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hn h) rfl

private theorem multiple_eq_self_or_double {p u : ℕ} (hp : 0 < p) (hu : 0 < u)
    (hbound : u ≤ 2*p) (h : p ∣ u) : u = p ∨ u = 2*p := by
  obtain ⟨t, ht⟩ := h
  have ht0 : 0 < t := by
    by_contra! h
    simp [show t = 0 by omega] at ht
    omega
  have ht2 : t ≤ 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left p (show 3 ≤ t by omega)
    omega
  interval_cases t <;> omega

private theorem no_prime_length {p u w : ℕ} (hp : p.Prime) (hp13 : p % 24 = 13)
    (hu : 0 < u) (hbound : u ≤ 2*p) (hw : 2*u*(3*p+u) = w^2) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases h : p ∣ u
  · have h3 := congrArg (fun n : ℕ => (n : ZMod 3)) hw
    push_cast at h3
    rw [show (3 : ZMod 3) = 0 by decide, show (2 : ZMod 3) = -1 by decide] at h3
    have hu3 : 3 ∣ u := three_dvd_of_neg_sq (w := w) (by linear_combination -h3)
    rcases multiple_eq_self_or_double hp.pos hu hbound h with h | h <;> omega
  · have h0 : (u : ZMod p) ≠ 0 := fun h0 => h ((ZMod.natCast_eq_zero_iff u p).mp h0)
    have hmod := congrArg (fun n : ℕ => (n : ZMod p)) hw
    push_cast at hmod
    rw [ZMod.natCast_self] at hmod
    exact two_nonsquare (by omega : p % 8 = 5)
      (isSquare_of_sq_eq_mul_sq (w := (w : ZMod p)) h0 (by linear_combination -hmod))

/-- Equal largest lengths force distinct positive factors of \(p^2\)
whose sum is at most \(4p\). -/
private theorem no_equal_largest {p u w : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : 0 < u) (hbound : u ≤ 2*p) (hw : 4*u*(4*p+u) = w^2) : False := by
  have hw2 : 2 ∣ w := Nat.prime_two.dvd_of_dvd_pow (n := 2)
    ⟨2*u*(4*p+u), by nlinarith only [hw]⟩
  obtain ⟨v, hv⟩ := hw2
  rw [hv] at hw
  have hsq : u*(4*p+u) = v^2 := by nlinarith only [hw]
  have hv0 : 0 < v := by
    have hpos : 0 < u*(4*p+u) := by positivity
    by_contra! h
    simp [show v = 0 by omega] at hsq
    omega
  have hlt : v < 2*p+u := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    nlinarith only [hsq, hh, sq_pos_of_pos hp.pos]
  let a := 2*p+u-v
  let b := 2*p+u+v
  have hab : a*b = 4*p^2 := by
    have he : a+v = 2*p+u := Nat.sub_add_cancel hlt.le
    have hm := congrArg (fun z : ℕ => z*b) he
    dsimp only [b] at hm ⊢
    nlinarith only [hm, hsq]
  have hadd : a+b = 2*(2*p+u) := by dsimp [a, b]; omega
  have had : 2 ∣ a := by
    have hd : 2 ∣ a*b := ⟨2*p^2, by omega⟩
    rcases Nat.prime_two.dvd_mul.mp hd with ha | hb
    · exact ha
    · omega
  have hbd : 2 ∣ b := by omega
  obtain ⟨s, hs⟩ := had
  obtain ⟨t, ht⟩ := hbd
  have hprod : s*t = p^2 := by rw [hs, ht] at hab; nlinarith only [hab]
  have hslt : s < t := by dsimp [a, b] at hs ht; omega
  have hsltp : s < p := by
    by_contra! hl
    have hmul := Nat.mul_le_mul_right t hl
    have hmul' := Nat.mul_lt_mul_of_pos_left (show p < t by omega) hp.pos
    nlinarith only [hprod, hmul, hmul']
  have hsone : s = 1 := by
    have hsd : s ∣ p^2 := ⟨t, hprod.symm⟩
    obtain ⟨j, hj, hje⟩ := (Nat.dvd_prime_pow hp).mp hsd
    interval_cases j
    · simpa using hje
    · simp at hje
      omega
    · nlinarith [Nat.le_mul_self p]
  have htbig : t = p^2 := by simpa [hsone] using hprod
  have hsum : s+t ≤ 4*p := by omega
  have hprod' := Nat.mul_le_mul_right p hp5
  nlinarith only [hsone, htbig, hsum, hprod', hp.pos]

private theorem not_dvd_tangent {p u v w : ℕ} (hp : p.Prime) (hp13 : p % 24 = 13)
    (hu : 0 < u) (hv : 0 < v) (hu' : u ≤ 2*p) (hv' : v ≤ 2*p)
    (he : 2*u*v*(2*p+u+v) = p*w^2) : ¬ p ∣ u := by
  intro h
  rcases multiple_eq_self_or_double hp.pos hu hu' h with rfl | rfl
  · apply no_prime_length hp hp13 hv hv'
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    nlinarith only [he]
  · apply no_equal_largest hp (by omega) hv hv'
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    nlinarith only [he]

private theorem square_factors {a b z : ℕ} (hcp : a.Coprime b) (h : a*b = z^2) :
    ∃ x y : ℕ, a = x^2 ∧ b = y^2 := by
  have hg (u v : ℕ) (huv : u.Coprime v) : IsUnit (gcd u v) := by
    rw [gcd_eq_nat_gcd, show u.gcd v = 1 from huv]
    exact isUnit_one
  obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow (hg a b hcp) h
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow (hg b a hcp.symm) (by rwa [mul_comm b a])
  exact ⟨x, y, hx, hy⟩

private theorem range_of_even_factor {p u v z : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5)
    (hu : 0 < u) (hv : 0 < v) (hu' : 3*u ≤ 2*p) (hv' : 3*v ≤ 2*p)
    (hs : u+v = p) (hprod : u*v = 10*z^2) (hu2 : 2 ∣ u) : InQuadraticRange p := by
  have hcp : u.Coprime v := by
    apply Nat.coprime_self_add_right.mp
    rw [hs]
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hu (by omega))).symm
  have hp5 : Nat.Prime 5 := by decide
  have h5 : 5 ∣ u*v := ⟨2*z^2, by rw [hprod]; ring⟩
  rcases hp5.dvd_mul.mp h5 with h5u | h5v
  · have h10u : 10 ∣ u := (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd hu2 h5u
    obtain ⟨a, ha⟩ := h10u
    have hab : a*v = z^2 := by rw [ha] at hprod; nlinarith only [hprod]
    have hcp' : a.Coprime v := Nat.Coprime.of_dvd_left ⟨10, by rw [ha]; ring⟩ hcp
    obtain ⟨x, y, hx, hy⟩ := square_factors hcp' hab
    have hrep : y^2+10*x^2 = p := by rw [← hx, ← hy, ← ha, add_comm, hs]
    have hrep' := congrArg (fun n : ℕ => (n : ZMod 8)) hrep
    push_cast at hrep'
    have hmod : (p : ZMod 8) = 5 := by
      simpa only [hp8, Nat.cast_ofNat] using (ZMod.natCast_mod p 8).symm
    exact False.elim ((by decide : ∀ a b : ZMod 8, a^2+10*b^2 ≠ 5)
      (y : ZMod 8) (x : ZMod 8) (hrep'.trans hmod))
  · obtain ⟨a, ha⟩ := hu2
    obtain ⟨b, hb⟩ := h5v
    have hab : a*b = z^2 := by rw [ha, hb] at hprod; nlinarith only [hprod]
    have hcp' : a.Coprime b :=
      Nat.Coprime.of_dvd ⟨2, by rw [ha]; ring⟩ ⟨5, by rw [hb]; ring⟩ hcp
    obtain ⟨x, y, hx, hy⟩ := square_factors hcp' hab
    have huform : u = 2*x^2 := ha.trans (congrArg (2*·) hx)
    have hvform : v = 5*y^2 := hb.trans (congrArg (5*·) hy)
    have hxpos : 0 < x := by
      apply Nat.pos_of_ne_zero
      intro hz
      simp [huform, hz] at hu
    have hypos : 0 < y := by
      apply Nat.pos_of_ne_zero
      intro hz
      simp [hvform, hz] at hv
    exact ⟨x, y, hxpos, hypos, by omega, by omega, by omega⟩

/-- Reducing modulo 3 forces both lengths to be divisible by 3.
After division their sum is prime, so their square parts separate. -/
private theorem range_of_sum_three {p k m w : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5)
    (hk : 0 < k) (hm : 0 < m) (hk' : k ≤ 2*p) (hm' : m ≤ 2*p)
    (hs : k+m = 3*p) (hw : 10*k*m = w^2) : InQuadraticRange p := by
  have hsum : (k : ZMod 3) + m = 0 := by
    have h := congrArg (fun n : ℕ => (n : ZMod 3)) hs
    push_cast at h
    simpa only [show (3 : ZMod 3) = 0 by decide, zero_mul] using h
  have hmod := congrArg (fun n : ℕ => (n : ZMod 3)) hw
  push_cast at hmod
  rw [show (10 : ZMod 3) = 1 by decide, one_mul] at hmod
  have hkd : 3 ∣ k := three_dvd_of_neg_sq (w := w)
    (by linear_combination -hmod + (k : ZMod 3)*hsum)
  have hmd : 3 ∣ m := by omega
  have hwd : 3 ∣ w := Nat.prime_three.dvd_of_dvd_pow (n := 2)
    (hw ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hkd 10) m)
  obtain ⟨u, hu⟩ := hkd
  obtain ⟨v, hv⟩ := hmd
  obtain ⟨a, ha⟩ := hwd
  rw [hu, hv, ha] at hw
  have hsq : 10*u*v = a^2 := by nlinarith only [hw]
  have h2 : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow (n := 2)
    ⟨5*u*v, by rw [← hsq]; ring⟩
  have hp5 : Nat.Prime 5 := by decide
  have h5 : 5 ∣ a := hp5.dvd_of_dvd_pow (n := 2)
    ⟨2*u*v, by rw [← hsq]; ring⟩
  have h10 : 10 ∣ a := (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2 h5
  obtain ⟨z, hz⟩ := h10
  rw [hz] at hsq
  have hprod : u*v = 10*z^2 := by nlinarith only [hsq]
  have h2prod : 2 ∣ u*v := ⟨5*z^2, by rw [hprod]; ring⟩
  rcases Nat.prime_two.dvd_mul.mp h2prod with h2u | h2v
  · exact range_of_even_factor (u := u) (v := v) hp hp8 (by omega) (by omega) (by omega)
      (by omega) (by omega) hprod h2u
  · exact range_of_even_factor (u := v) (v := u) (z := z) hp hp8 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by simpa only [mul_comm v u] using hprod) h2v

/-- Felix Huber's tangent-length case split for primes congruent to 13 modulo 24 (OEIS A401193). -/
private theorem range_of_attained {p : ℕ} (hp : p.Prime) (hp13 : p % 24 = 13)
    (hat : Attained (2*p)) : InQuadraticRange p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp8 : p % 8 = 5 := by omega
  obtain ⟨k, m, A, hm, hmk, hkp, hA⟩ := hat
  have hk : 0 < k := by omega
  have hmp : m ≤ 2*p := hmk.trans hkp
  have hpdA : p ∣ A := hp.dvd_of_dvd_pow (n := 2)
    ⟨2*k*m*(2*p+k+m), by rw [← hA]; ring⟩
  obtain ⟨w, hw⟩ := hpdA
  have he : 2*k*m*(2*p+k+m) = p*w^2 := by
    rw [hw] at hA
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    nlinarith only [hA]
  have hkd : ¬ p ∣ k := not_dvd_tangent hp hp13 hk hm hkp hmp he
  have hmd : ¬ p ∣ m := not_dvd_tangent (w := w) hp hp13 hm hk hmp hkp (by linear_combination he)
  have h2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have ht : p ∣ 2*p+k+m := by
    have hd : p ∣ 2*k*m*(2*p+k+m) := ⟨w^2, he⟩
    simpa only [hp.dvd_mul, h2, hkd, hmd, false_or] using hd
  have hsum : p ∣ k+m := (Nat.dvd_add_iff_right (dvd_mul_left p 2)).mpr
    (by simpa only [Nat.add_assoc] using ht)
  have hklt : k < 2*p := by
    refine lt_of_le_of_ne hkp ?_
    intro h
    exact hkd ⟨2, by omega⟩
  obtain ⟨t, ht⟩ := hsum
  have ht0 : 0 < t := by
    by_contra! h
    simp [show t = 0 by omega] at ht
    omega
  have ht4 : t < 4 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  have hsq : (2*(2+t))*k*m = w^2 := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [Nat.add_assoc (2*p) k m, ht] at he
    nlinarith only [he]
  have hsmod : (k : ZMod p) + m = 0 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) ht
    push_cast at h
    simpa using h
  have hk0 : (k : ZMod p) ≠ 0 := fun h => hkd ((ZMod.natCast_eq_zero_iff k p).mp h)
  interval_cases t
  · change 6*k*m = w^2 at hsq
    have hmod := congrArg (fun n : ℕ => (n : ZMod p)) hsq
    push_cast at hmod
    have hs : IsSquare (-6 : ZMod p) := isSquare_of_sq_eq_mul_sq (w := (w : ZMod p)) hk0
      (by linear_combination -hmod + 6*(k : ZMod p)*hsmod)
    have hleg : legendreSym p (-6) = -1 := by
      rw [legendre_neg_six hp8, legendre_three_of_mod (by omega : p % 3 = 1)]
      simp
    have hn : ¬ IsSquare (-6 : ZMod p) := by
      simpa using (legendreSym.eq_neg_one_iff p (a := -6)).mp hleg
    exact (hn hs).elim
  · change 8*k*m = w^2 at hsq
    have hmod := congrArg (fun n : ℕ => (n : ZMod p)) hsq
    push_cast at hmod
    have h20 : (2 : ZMod p) ≠ 0 := by
      exact_mod_cast (cast_ne_zero_of_pos_of_lt (p := p) (a := 2) (by decide) (by omega))
    have hs : IsSquare (-2 : ZMod p) :=
      isSquare_of_sq_eq_mul_sq (w := (w : ZMod p)) (mul_ne_zero h20 hk0)
        (by linear_combination -hmod + 8*(k : ZMod p)*hsmod)
    have hclass := (ZMod.exists_sq_eq_neg_two_iff (by omega : p ≠ 2)).mp hs
    omega
  · exact range_of_sum_three hp hp8 hk hm hkp hmp (by omega) hsq

end OMA.OeisA401194H2

open OMA.OeisA401194H2

theorem OMA.solution : OMA.R_oeis_a401194_R1.H2 := by
  intro p hp hclass hrange
  constructor
  · intro hn
    by_contra h
    rcases hclass with h5 | h7
    · have hp5 : p % 24 = 5 := by
        have h3 : ¬3 ∣ p := by
          intro hd
          rcases (Nat.dvd_prime hp).mp hd with hh | hh <;> omega
        omega
      exact hn (attained_of_five_mod_twenty_four hp hp5)
    · exact hn (attained_of_seven_mod_eight hp h7)
  · intro hp13 ha
    exact hrange (range_of_attained hp hp13 ha)
