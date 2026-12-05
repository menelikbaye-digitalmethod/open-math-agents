import OMAStatements.S_oeis_a113570

-- Adapted from https://github.com/lefttosolve2/open-math-agents/pull/90900

namespace HarmonicCover136

open Finset

-- Part 1: rational arithmetic and the exact prime-power criterion.
def BadRat (p : ℕ) (x : ℚ) : Prop := p ∣ x.num.natAbs
instance (p : ℕ) (x : ℚ) : Decidable (BadRat p x) :=
  inferInstanceAs (Decidable (p ∣ x.num.natAbs))
def Bad (p m : ℕ) : Prop := BadRat p (harmonic m)
instance (p m : ℕ) : Decidable (Bad p m) :=
  inferInstanceAs (Decidable (BadRat p (harmonic m)))

theorem bad_den {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : BadRat p x) : ¬ p ∣ x.den := by
  intro hd
  have h : p ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd hx hd
  have hr : Nat.gcd x.num.natAbs x.den = 1 := x.reduced
  rw [hr] at h
  exact hp.not_dvd_one h

theorem cross {x : ℚ} {a : ℤ} {b : ℕ} (hb : b ≠ 0)
    (h : x = (a : ℚ) / (b : ℚ)) : x.num.natAbs * b = a.natAbs * x.den := by
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have h1 : x * (b : ℚ) = (a : ℚ) := (eq_div_iff hbq).mp h
  have h2 : (x.num : ℚ) * (b : ℚ) = (a : ℚ) * (x.den : ℚ) := by
    rw [← Rat.mul_den_eq_num x, ← h1]
    ring
  have h3 : x.num * (b : ℤ) = a * (x.den : ℤ) := by exact_mod_cast h2
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs h3

theorem bad_fraction {p : ℕ} (hp : p.Prime) {x : ℚ} {a : ℤ} {b : ℕ}
    (hb : ¬ p ∣ b) (ha : p ∣ a.natAbs) (h : x = (a : ℚ) / (b : ℚ)) : BadRat p x := by
  have hb0 : b ≠ 0 := by intro he; subst b; exact hb (dvd_zero p)
  have hh := cross hb0 h
  have hmul : p ∣ x.num.natAbs * b := by rw [hh]; exact dvd_mul_of_dvd_left ha _
  exact (hp.dvd_mul.mp hmul).resolve_right hb

theorem bad_fraction_num {p : ℕ} (hp : p.Prime) {x : ℚ} {a : ℤ} {b : ℕ}
    (hb : b ≠ 0) (hx : BadRat p x) (h : x = (a : ℚ) / (b : ℚ)) : p ∣ a.natAbs := by
  have hh := cross hb h
  have hh' : p ∣ a.natAbs * x.den := by rw [← hh]; exact dvd_mul_of_dvd_left hx _
  exact (hp.dvd_mul.mp hh').resolve_right (bad_den hp hx)

theorem intdvd {p : ℕ} {a : ℤ} : (p : ℤ) ∣ a ↔ p ∣ a.natAbs := by
  exact Int.ofNat_dvd_left

theorem bad_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : BadRat p x) (hy : BadRat p y) : BadRat p (x+y) := by
  apply bad_fraction hp (a := x.num * (y.den : ℤ) + y.num * (x.den : ℤ)) (b := x.den*y.den)
  · exact fun h => (hp.dvd_mul.mp h).elim (bad_den hp hx) (bad_den hp hy)
  · apply intdvd.mp
    exact dvd_add (dvd_mul_of_dvd_left (intdvd.mpr hx) _) (dvd_mul_of_dvd_left (intdvd.mpr hy) _)
  · have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
    push_cast
    apply (eq_div_iff (mul_ne_zero hxd hyd)).mpr
    rw [add_mul]
    calc
      x * (↑x.den * ↑y.den) + y * (↑x.den * ↑y.den) =
          (x * ↑x.den) * ↑y.den + (y * ↑y.den) * ↑x.den := by ring
      _ = _ := by simp only [Rat.mul_den_eq_num]

theorem bad_sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : BadRat p x) (hy : BadRat p y) : BadRat p (x-y) := by
  apply bad_fraction hp (a := x.num * (y.den : ℤ) - y.num * (x.den : ℤ)) (b := x.den*y.den)
  · exact fun h => (hp.dvd_mul.mp h).elim (bad_den hp hx) (bad_den hp hy)
  · apply intdvd.mp
    exact dvd_sub (dvd_mul_of_dvd_left (intdvd.mpr hx) _) (dvd_mul_of_dvd_left (intdvd.mpr hy) _)
  · have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
    push_cast
    apply (eq_div_iff (mul_ne_zero hxd hyd)).mpr
    rw [sub_mul]
    calc
      x * (↑x.den * ↑y.den) - y * (↑x.den * ↑y.den) =
          (x * ↑x.den) * ↑y.den - (y * ↑y.den) * ↑x.den := by ring
      _ = _ := by simp only [Rat.mul_den_eq_num]

theorem bad_mul_nat {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : BadRat p x) (c : ℕ) :
    BadRat p ((c : ℚ)*x) := by
  apply bad_fraction hp (a := (c : ℤ)*x.num) (b := x.den) (bad_den hp hx)
  · exact intdvd.mp (dvd_mul_of_dvd_right (intdvd.mpr hx) _)
  · push_cast
    rw [mul_div_assoc, Rat.num_div_den]

theorem missing_scaled {p : ℕ} (hp : p.Prime) (e : ℕ) (a : ℤ) (b : ℕ)
    (h : ¬ p^e ∣ b) : BadRat p ((p : ℚ)^e * ((a : ℚ)/(b : ℚ))) := by
  induction e generalizing b with
  | zero => exact False.elim (h (by simp))
  | succ e ih =>
    by_cases hb : p ∣ b
    · obtain ⟨c, rfl⟩ := hb
      have hc : ¬ p^e ∣ c := by
        intro hd
        apply h
        rw [pow_succ']
        exact Nat.mul_dvd_mul_left p hd
      have hq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have heq : (p : ℚ)^(e+1) * ((a : ℚ)/((p*c : ℕ) : ℚ)) =
          (p : ℚ)^e * ((a : ℚ)/(c : ℚ)) := by
        have hc0 : c ≠ 0 := by intro he; subst c; exact hc (dvd_zero _)
        have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc0
        push_cast
        rw [pow_succ']
        field_simp
        <;> ring
      rw [heq]
      exact ih c hc
    · apply bad_fraction hp (a := (p : ℤ)^(e+1)*a) (b := b) hb
      · apply intdvd.mp
        exact dvd_mul_of_dvd_left (by rw [pow_succ']; exact dvd_mul_right _ _) _
      · push_cast
        rw [mul_div_assoc]

theorem scale_diff {p : ℕ} (hp : p.Prime) (e m : ℕ) :
    BadRat p ((p : ℚ)^e * harmonic m - harmonic (m / p^e)) := by
  induction m with
  | zero => simp [BadRat]
  | succ m ih =>
    have hpow : 0 < p^e := pow_pos hp.pos _
    by_cases hd : p^e ∣ m+1
    · have hdiv : (m+1)/p^e = m/p^e+1 := by
        simp [Nat.succ_div, hd]
      have hmul : (m+1)/p^e * p^e = m+1 := Nat.div_mul_cancel hd
      have hmulq : (( (m+1)/p^e : ℕ) : ℚ) * (p : ℚ)^e = (m+1 : ℕ) := by exact_mod_cast hmul
      have hq : (((m+1)/p^e : ℕ) : ℚ) ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at hmulq
        have hm : ((m+1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
        exact hm hmulq.symm
      have hpq : (p : ℚ)^e ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      have hterm : (p : ℚ)^e * (((m+1 : ℕ) : ℚ)⁻¹) =
          (((m/p^e+1 : ℕ) : ℚ)⁻¹) := by
        rw [← hdiv, ← hmulq]
        field_simp <;> ring
      rw [harmonic_succ, hdiv, harmonic_succ, mul_add, hterm]
      have hcancel : (p : ℚ)^e * harmonic m + (((m/p^e+1 : ℕ) : ℚ)⁻¹) -
          (harmonic (m/p^e) + (((m/p^e+1 : ℕ) : ℚ)⁻¹)) =
          (p : ℚ)^e * harmonic m - harmonic (m/p^e) := by ring
      rw [hcancel]
      exact ih
    · have hdiv : (m+1)/p^e = m/p^e := by simp [Nat.succ_div, hd]
      have hterm := missing_scaled hp e 1 (m+1) hd
      simp only [Int.cast_one, one_div] at hterm
      rw [harmonic_succ, hdiv, mul_add]
      have hcancel : (p : ℚ)^e * harmonic m + (p : ℚ)^e * (((m+1 : ℕ) : ℚ)⁻¹) -
          harmonic (m/p^e) = ((p : ℚ)^e * harmonic m - harmonic (m/p^e)) +
            (p : ℚ)^e * (((m+1 : ℕ) : ℚ)⁻¹) := by ring
      rw [hcancel]
      exact bad_add hp ih hterm

theorem missing_bad {p : ℕ} (hp : p.Prime) {e m : ℕ}
    (h : ¬ p^e ∣ (harmonic m).den) : Bad p (m/p^e) := by
  have h1 := missing_scaled hp e (harmonic m).num (harmonic m).den h
  rw [Rat.num_div_den] at h1
  have h2 := scale_diff hp e m
  unfold Bad
  have hq : harmonic (m / p^e) = (p : ℚ)^e * harmonic m -
      ((p : ℚ)^e * harmonic m - harmonic (m / p^e)) := by ring
  rw [hq]
  exact bad_sub hp h1 h2

theorem bad_parent {p m : ℕ} (hp : p.Prime) (h : Bad p m) : Bad p (m/p) := by
  have h1 := bad_mul_nat hp (x := harmonic m) h p
  have h2 := scale_diff hp 1 m
  simp only [pow_one] at h2
  unfold Bad
  have hq : harmonic (m / p) = (p : ℚ) * harmonic m -
      ((p : ℚ) * harmonic m - harmonic (m / p)) := by ring
  rw [hq]
  exact bad_sub hp h1 h2

theorem not_bad_one (p : ℕ) (hp : p.Prime) : ¬ Bad p 1 := by
  have h : harmonic 1 = 1 := by decide +kernel
  rw [Bad,BadRat,h]
  simpa using hp.not_dvd_one

theorem not_bad_two {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : ¬ Bad p 2 := by
  intro h
  have hval : harmonic 2 = (3:ℚ)/2 := by decide +kernel
  have hh := bad_fraction_num hp (x := harmonic 2) (a := 3) (b := 2) (by decide) h (by simpa using hval)
  have hh' : p ∣ 3 := hh
  have := Nat.le_of_dvd (by decide : 0 < 3) hh'
  omega

theorem bad_zero (p : ℕ) : Bad p 0 := by simp [Bad, BadRat]

-- The reverse direction requires a positive exponent.
theorem dvd_prime_power_base {p e : ℕ} (he : 0 < e) : p ∣ p^e := by
  cases e with
  | zero => omega
  | succ e => rw [pow_succ']; exact dvd_mul_right _ _

theorem scaled_bad_iff_missing {p : ℕ} (hp : p.Prime) {e : ℕ}
    (he : 0 < e) (x : ℚ) :
    BadRat p ((p : ℚ)^e * x) ↔ ¬ p^e ∣ x.den := by
  constructor
  · intro hb hd
    have hpd : p ∣ x.den := dvd_trans (dvd_prime_power_base he) hd
    obtain ⟨c, hc⟩ := hd
    have hc0 : c ≠ 0 := by
      intro hz
      exact x.den_nz (by simpa [hz] using hc)
    have hpq : (p : ℚ)^e ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc0
    have hcast : (x.den : ℚ) = (p : ℚ)^e * (c : ℚ) := by exact_mod_cast hc
    have hscaled : (p : ℚ)^e * x = (x.num : ℚ) / (c : ℚ) := by
      calc
        (p : ℚ)^e * x = (p : ℚ)^e * ((x.num : ℚ) / (x.den : ℚ)) := by
          rw [Rat.num_div_den]
        _ = (x.num : ℚ) / (c : ℚ) := by
          rw [hcast]
          field_simp [hpq, hcq] <;> ring
    have hx : BadRat p x := bad_fraction_num hp hc0 hb hscaled
    exact bad_den hp hx hpd
  · intro h
    have hh := missing_scaled hp e x.num x.den h
    rw [Rat.num_div_den] at hh
    exact hh

theorem quotient_bad_iff {p : ℕ} (hp : p.Prime) {e m : ℕ} (he : 0 < e) :
    Bad p (m / p^e) ↔ ¬ p^e ∣ (harmonic m).den := by
  constructor
  · intro h
    have hb : BadRat p ((p : ℚ)^e * harmonic m) := by
      have hq : (p : ℚ)^e * harmonic m =
          ((p : ℚ)^e * harmonic m - harmonic (m / p^e)) + harmonic (m / p^e) := by ring
      rw [hq]
      exact bad_add hp (scale_diff hp e m) h
    exact (scaled_bad_iff_missing hp he (harmonic m)).mp hb
  · exact missing_bad hp

-- The leading digit controls the exact valuation, not merely a lower bound.
theorem harmonic_valuation_leading_digit {p f m : ℕ} (hp : p.Prime)
    (hlo : p^f ≤ m) (hhi : m < p^(f+1))
    (hk : ¬ p ∣ (harmonic (m / p^f)).num.natAbs) :
    padicValRat p (harmonic m) = -(f : ℤ) := by
  have hgood : ¬ Bad p (m / p^f) := hk
  have hd : p^f ∣ (harmonic m).den := by
    by_contra h
    exact hgood (missing_bad hp h)
  have hbad : Bad p (m / p^(f+1)) := by
    rw [Nat.div_eq_of_lt hhi]
    exact bad_zero p
  have hn : ¬ p^(f+1) ∣ (harmonic m).den :=
    (quotient_bad_iff hp (Nat.succ_pos f)).mp hbad
  have hd0 := (harmonic m).den_nz
  have hfac : (harmonic m).den.factorization p = f := by
    have h1 := (hp.pow_dvd_iff_le_factorization hd0).mp hd
    have h2 : ¬ f+1 ≤ (harmonic m).den.factorization p := by
      intro h
      exact hn ((hp.pow_dvd_iff_le_factorization hd0).mpr h)
    omega
  have hnum : ¬ p ∣ (harmonic m).num.natAbs := by
    intro h
    by_cases hf : f = 0
    · exact hgood (by simpa [hf, Bad, BadRat] using h)
    · have hx : BadRat p (harmonic m) := h
      exact bad_den hp hx (dvd_trans (dvd_prime_power_base (by omega : 0 < f)) hd)
  have hvnum : padicValInt p (harmonic m).num = 0 :=
    padicValInt.eq_zero_of_not_dvd (fun h => hnum (intdvd.mp h))
  have hvden : padicValNat p (harmonic m).den = f := by
    simpa only [Nat.factorization_def (harmonic m).den hp] using hfac
  simp only [padicValRat_def, hvnum, hvden, Nat.cast_zero, zero_sub]

theorem harmonic_valuation_leading_one {p f m : ℕ} (hp : p.Prime)
    (hlo : p^f ≤ m) (hhi : m < p^(f+1)) (hk : m / p^f = 1) :
    padicValRat p (harmonic m) = -(f : ℤ) := by
  apply harmonic_valuation_leading_digit hp hlo hhi
  rw [hk]
  exact not_bad_one p hp

theorem no_adj {p j : ℕ} (hp : p.Prime) (h : Bad p j) : ¬ Bad p (j+1) := by
  intro h'
  have hd := bad_sub hp (x := harmonic (j+1)) (y := harmonic j) h' h
  have hval : harmonic (j+1) - harmonic j = (1:ℚ)/((j+1 : ℕ) : ℚ) := by
    rw [harmonic_succ]
    rw [one_div] <;> ring
  have hh := bad_fraction_num hp (a := 1) (b := j+1) (Nat.succ_ne_zero _) hd (by simpa using hval)
  have hh' : p ∣ 1 := hh
  exact hp.not_dvd_one hh'

theorem gap_two {p j : ℕ} (hp : p.Prime) (h : Bad p j) (h' : Bad p (j+2)) : p ∣ 2*j+3 := by
  have hd := bad_sub hp (x := harmonic (j+2)) (y := harmonic j) h' h
  have hb : (j+1)*(j+2) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hval : harmonic (j+2) - harmonic j = ((2*j+3 : ℕ) : ℚ)/(((j+1)*(j+2) : ℕ) : ℚ) := by
    rw [show j+2 = (j+1)+1 by omega, harmonic_succ, harmonic_succ]
    push_cast
    have h1 : (j : ℚ)+1 ≠ 0 := by positivity
    have h2 : (j : ℚ)+1+1 ≠ 0 := by positivity
    field_simp
    <;> ring
  have hh := bad_fraction_num hp (a := ((2*j+3 : ℕ) : ℤ)) (b := (j+1)*(j+2)) hb hd (by simpa only [Int.cast_natCast] using hval)
  change p ∣ (((2*j+3 : ℕ) : ℤ).natAbs) at hh
  simpa only [Int.natAbs_natCast] using hh

-- Part 2: the finite exceptional-prime calculation and counting argument.
theorem bad_two {m : ℕ} (h : Bad 2 m) : m = 0 := by
  refine (@Nat.strong_induction_on (fun j => Bad 2 j → j=0) m ?_) h
  intro j ih hj
  by_contra hj0
  have hh := bad_parent (by decide : Nat.Prime 2) hj
  have hlt : j/2 < j := Nat.div_lt_self (by omega) (by decide)
  have hz := ih (j/2) hlt hh
  have hsmall : j=1 := by omega
  subst j
  exact not_bad_one 2 (by decide) hj

-- Exact rational certificates for the finite 3-adic check.  Each step
-- checks one rational addition rather than reducing a large harmonic sum.
theorem harmonic_cert_step (j : ℕ) (x y : ℚ)
    (hx : harmonic j = x) (hy : x + (((j + 1 : ℕ) : ℚ)⁻¹) = y) :
    harmonic (j + 1) = y := by
  rw [harmonic_succ, hx, hy]

theorem harmonic_cert_0 : harmonic 0 = (0 : ℚ) := by simp

theorem harmonic_cert_1 : harmonic 1 = ((1 : ℤ) : ℚ) / ((1 : ℕ) : ℚ) := by
  exact harmonic_cert_step 0 ((0 : ℚ)) (((1 : ℤ) : ℚ) / ((1 : ℕ) : ℚ)) harmonic_cert_0
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_2 : harmonic 2 = ((3 : ℤ) : ℚ) / ((2 : ℕ) : ℚ) := by
  exact harmonic_cert_step 1 (((1 : ℤ) : ℚ) / ((1 : ℕ) : ℚ)) (((3 : ℤ) : ℚ) / ((2 : ℕ) : ℚ)) harmonic_cert_1
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_3 : harmonic 3 = ((11 : ℤ) : ℚ) / ((6 : ℕ) : ℚ) := by
  exact harmonic_cert_step 2 (((3 : ℤ) : ℚ) / ((2 : ℕ) : ℚ)) (((11 : ℤ) : ℚ) / ((6 : ℕ) : ℚ)) harmonic_cert_2
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_4 : harmonic 4 = ((25 : ℤ) : ℚ) / ((12 : ℕ) : ℚ) := by
  exact harmonic_cert_step 3 (((11 : ℤ) : ℚ) / ((6 : ℕ) : ℚ)) (((25 : ℤ) : ℚ) / ((12 : ℕ) : ℚ)) harmonic_cert_3
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_5 : harmonic 5 = ((137 : ℤ) : ℚ) / ((60 : ℕ) : ℚ) := by
  exact harmonic_cert_step 4 (((25 : ℤ) : ℚ) / ((12 : ℕ) : ℚ)) (((137 : ℤ) : ℚ) / ((60 : ℕ) : ℚ)) harmonic_cert_4
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_6 : harmonic 6 = ((49 : ℤ) : ℚ) / ((20 : ℕ) : ℚ) := by
  exact harmonic_cert_step 5 (((137 : ℤ) : ℚ) / ((60 : ℕ) : ℚ)) (((49 : ℤ) : ℚ) / ((20 : ℕ) : ℚ)) harmonic_cert_5
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_7 : harmonic 7 = ((363 : ℤ) : ℚ) / ((140 : ℕ) : ℚ) := by
  exact harmonic_cert_step 6 (((49 : ℤ) : ℚ) / ((20 : ℕ) : ℚ)) (((363 : ℤ) : ℚ) / ((140 : ℕ) : ℚ)) harmonic_cert_6
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_8 : harmonic 8 = ((761 : ℤ) : ℚ) / ((280 : ℕ) : ℚ) := by
  exact harmonic_cert_step 7 (((363 : ℤ) : ℚ) / ((140 : ℕ) : ℚ)) (((761 : ℤ) : ℚ) / ((280 : ℕ) : ℚ)) harmonic_cert_7
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_9 : harmonic 9 = ((7129 : ℤ) : ℚ) / ((2520 : ℕ) : ℚ) := by
  exact harmonic_cert_step 8 (((761 : ℤ) : ℚ) / ((280 : ℕ) : ℚ)) (((7129 : ℤ) : ℚ) / ((2520 : ℕ) : ℚ)) harmonic_cert_8
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_10 : harmonic 10 = ((7381 : ℤ) : ℚ) / ((2520 : ℕ) : ℚ) := by
  exact harmonic_cert_step 9 (((7129 : ℤ) : ℚ) / ((2520 : ℕ) : ℚ)) (((7381 : ℤ) : ℚ) / ((2520 : ℕ) : ℚ)) harmonic_cert_9
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_11 : harmonic 11 = ((83711 : ℤ) : ℚ) / ((27720 : ℕ) : ℚ) := by
  exact harmonic_cert_step 10 (((7381 : ℤ) : ℚ) / ((2520 : ℕ) : ℚ)) (((83711 : ℤ) : ℚ) / ((27720 : ℕ) : ℚ)) harmonic_cert_10
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_12 : harmonic 12 = ((86021 : ℤ) : ℚ) / ((27720 : ℕ) : ℚ) := by
  exact harmonic_cert_step 11 (((83711 : ℤ) : ℚ) / ((27720 : ℕ) : ℚ)) (((86021 : ℤ) : ℚ) / ((27720 : ℕ) : ℚ)) harmonic_cert_11
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_13 : harmonic 13 = ((1145993 : ℤ) : ℚ) / ((360360 : ℕ) : ℚ) := by
  exact harmonic_cert_step 12 (((86021 : ℤ) : ℚ) / ((27720 : ℕ) : ℚ)) (((1145993 : ℤ) : ℚ) / ((360360 : ℕ) : ℚ)) harmonic_cert_12
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_14 : harmonic 14 = ((1171733 : ℤ) : ℚ) / ((360360 : ℕ) : ℚ) := by
  exact harmonic_cert_step 13 (((1145993 : ℤ) : ℚ) / ((360360 : ℕ) : ℚ)) (((1171733 : ℤ) : ℚ) / ((360360 : ℕ) : ℚ)) harmonic_cert_13
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_15 : harmonic 15 = ((1195757 : ℤ) : ℚ) / ((360360 : ℕ) : ℚ) := by
  exact harmonic_cert_step 14 (((1171733 : ℤ) : ℚ) / ((360360 : ℕ) : ℚ)) (((1195757 : ℤ) : ℚ) / ((360360 : ℕ) : ℚ)) harmonic_cert_14
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_16 : harmonic 16 = ((2436559 : ℤ) : ℚ) / ((720720 : ℕ) : ℚ) := by
  exact harmonic_cert_step 15 (((1195757 : ℤ) : ℚ) / ((360360 : ℕ) : ℚ)) (((2436559 : ℤ) : ℚ) / ((720720 : ℕ) : ℚ)) harmonic_cert_15
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_17 : harmonic 17 = ((42142223 : ℤ) : ℚ) / ((12252240 : ℕ) : ℚ) := by
  exact harmonic_cert_step 16 (((2436559 : ℤ) : ℚ) / ((720720 : ℕ) : ℚ)) (((42142223 : ℤ) : ℚ) / ((12252240 : ℕ) : ℚ)) harmonic_cert_16
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_18 : harmonic 18 = ((14274301 : ℤ) : ℚ) / ((4084080 : ℕ) : ℚ) := by
  exact harmonic_cert_step 17 (((42142223 : ℤ) : ℚ) / ((12252240 : ℕ) : ℚ)) (((14274301 : ℤ) : ℚ) / ((4084080 : ℕ) : ℚ)) harmonic_cert_17
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_19 : harmonic 19 = ((275295799 : ℤ) : ℚ) / ((77597520 : ℕ) : ℚ) := by
  exact harmonic_cert_step 18 (((14274301 : ℤ) : ℚ) / ((4084080 : ℕ) : ℚ)) (((275295799 : ℤ) : ℚ) / ((77597520 : ℕ) : ℚ)) harmonic_cert_18
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_20 : harmonic 20 = ((55835135 : ℤ) : ℚ) / ((15519504 : ℕ) : ℚ) := by
  exact harmonic_cert_step 19 (((275295799 : ℤ) : ℚ) / ((77597520 : ℕ) : ℚ)) (((55835135 : ℤ) : ℚ) / ((15519504 : ℕ) : ℚ)) harmonic_cert_19
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_21 : harmonic 21 = ((18858053 : ℤ) : ℚ) / ((5173168 : ℕ) : ℚ) := by
  exact harmonic_cert_step 20 (((55835135 : ℤ) : ℚ) / ((15519504 : ℕ) : ℚ)) (((18858053 : ℤ) : ℚ) / ((5173168 : ℕ) : ℚ)) harmonic_cert_20
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_22 : harmonic 22 = ((19093197 : ℤ) : ℚ) / ((5173168 : ℕ) : ℚ) := by
  exact harmonic_cert_step 21 (((18858053 : ℤ) : ℚ) / ((5173168 : ℕ) : ℚ)) (((19093197 : ℤ) : ℚ) / ((5173168 : ℕ) : ℚ)) harmonic_cert_21
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_23 : harmonic 23 = ((444316699 : ℤ) : ℚ) / ((118982864 : ℕ) : ℚ) := by
  exact harmonic_cert_step 22 (((19093197 : ℤ) : ℚ) / ((5173168 : ℕ) : ℚ)) (((444316699 : ℤ) : ℚ) / ((118982864 : ℕ) : ℚ)) harmonic_cert_22
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_24 : harmonic 24 = ((1347822955 : ℤ) : ℚ) / ((356948592 : ℕ) : ℚ) := by
  exact harmonic_cert_step 23 (((444316699 : ℤ) : ℚ) / ((118982864 : ℕ) : ℚ)) (((1347822955 : ℤ) : ℚ) / ((356948592 : ℕ) : ℚ)) harmonic_cert_23
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_25 : harmonic 25 = ((34052522467 : ℤ) : ℚ) / ((8923714800 : ℕ) : ℚ) := by
  exact harmonic_cert_step 24 (((1347822955 : ℤ) : ℚ) / ((356948592 : ℕ) : ℚ)) (((34052522467 : ℤ) : ℚ) / ((8923714800 : ℕ) : ℚ)) harmonic_cert_24
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_26 : harmonic 26 = ((34395742267 : ℤ) : ℚ) / ((8923714800 : ℕ) : ℚ) := by
  exact harmonic_cert_step 25 (((34052522467 : ℤ) : ℚ) / ((8923714800 : ℕ) : ℚ)) (((34395742267 : ℤ) : ℚ) / ((8923714800 : ℕ) : ℚ)) harmonic_cert_25
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_27 : harmonic 27 = ((312536252003 : ℤ) : ℚ) / ((80313433200 : ℕ) : ℚ) := by
  exact harmonic_cert_step 26 (((34395742267 : ℤ) : ℚ) / ((8923714800 : ℕ) : ℚ)) (((312536252003 : ℤ) : ℚ) / ((80313433200 : ℕ) : ℚ)) harmonic_cert_26
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_28 : harmonic 28 = ((315404588903 : ℤ) : ℚ) / ((80313433200 : ℕ) : ℚ) := by
  exact harmonic_cert_step 27 (((312536252003 : ℤ) : ℚ) / ((80313433200 : ℕ) : ℚ)) (((315404588903 : ℤ) : ℚ) / ((80313433200 : ℕ) : ℚ)) harmonic_cert_27
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_29 : harmonic 29 = ((9227046511387 : ℤ) : ℚ) / ((2329089562800 : ℕ) : ℚ) := by
  exact harmonic_cert_step 28 (((315404588903 : ℤ) : ℚ) / ((80313433200 : ℕ) : ℚ)) (((9227046511387 : ℤ) : ℚ) / ((2329089562800 : ℕ) : ℚ)) harmonic_cert_28
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_30 : harmonic 30 = ((9304682830147 : ℤ) : ℚ) / ((2329089562800 : ℕ) : ℚ) := by
  exact harmonic_cert_step 29 (((9227046511387 : ℤ) : ℚ) / ((2329089562800 : ℕ) : ℚ)) (((9304682830147 : ℤ) : ℚ) / ((2329089562800 : ℕ) : ℚ)) harmonic_cert_29
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_31 : harmonic 31 = ((290774257297357 : ℤ) : ℚ) / ((72201776446800 : ℕ) : ℚ) := by
  exact harmonic_cert_step 30 (((9304682830147 : ℤ) : ℚ) / ((2329089562800 : ℕ) : ℚ)) (((290774257297357 : ℤ) : ℚ) / ((72201776446800 : ℕ) : ℚ)) harmonic_cert_30
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_32 : harmonic 32 = ((586061125622639 : ℤ) : ℚ) / ((144403552893600 : ℕ) : ℚ) := by
  exact harmonic_cert_step 31 (((290774257297357 : ℤ) : ℚ) / ((72201776446800 : ℕ) : ℚ)) (((586061125622639 : ℤ) : ℚ) / ((144403552893600 : ℕ) : ℚ)) harmonic_cert_31
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_33 : harmonic 33 = ((53676090078349 : ℤ) : ℚ) / ((13127595717600 : ℕ) : ℚ) := by
  exact harmonic_cert_step 32 (((586061125622639 : ℤ) : ℚ) / ((144403552893600 : ℕ) : ℚ)) (((53676090078349 : ℤ) : ℚ) / ((13127595717600 : ℕ) : ℚ)) harmonic_cert_32
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_34 : harmonic 34 = ((54062195834749 : ℤ) : ℚ) / ((13127595717600 : ℕ) : ℚ) := by
  exact harmonic_cert_step 33 (((53676090078349 : ℤ) : ℚ) / ((13127595717600 : ℕ) : ℚ)) (((54062195834749 : ℤ) : ℚ) / ((13127595717600 : ℕ) : ℚ)) harmonic_cert_33
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_35 : harmonic 35 = ((54437269998109 : ℤ) : ℚ) / ((13127595717600 : ℕ) : ℚ) := by
  exact harmonic_cert_step 34 (((54062195834749 : ℤ) : ℚ) / ((13127595717600 : ℕ) : ℚ)) (((54437269998109 : ℤ) : ℚ) / ((13127595717600 : ℕ) : ℚ)) harmonic_cert_34
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_36 : harmonic 36 = ((54801925434709 : ℤ) : ℚ) / ((13127595717600 : ℕ) : ℚ) := by
  exact harmonic_cert_step 35 (((54437269998109 : ℤ) : ℚ) / ((13127595717600 : ℕ) : ℚ)) (((54801925434709 : ℤ) : ℚ) / ((13127595717600 : ℕ) : ℚ)) harmonic_cert_35
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_37 : harmonic 37 = ((2040798836801833 : ℤ) : ℚ) / ((485721041551200 : ℕ) : ℚ) := by
  exact harmonic_cert_step 36 (((54801925434709 : ℤ) : ℚ) / ((13127595717600 : ℕ) : ℚ)) (((2040798836801833 : ℤ) : ℚ) / ((485721041551200 : ℕ) : ℚ)) harmonic_cert_36
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_38 : harmonic 38 = ((2053580969474233 : ℤ) : ℚ) / ((485721041551200 : ℕ) : ℚ) := by
  exact harmonic_cert_step 37 (((2040798836801833 : ℤ) : ℚ) / ((485721041551200 : ℕ) : ℚ)) (((2053580969474233 : ℤ) : ℚ) / ((485721041551200 : ℕ) : ℚ)) harmonic_cert_37
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_39 : harmonic 39 = ((2066035355155033 : ℤ) : ℚ) / ((485721041551200 : ℕ) : ℚ) := by
  exact harmonic_cert_step 38 (((2053580969474233 : ℤ) : ℚ) / ((485721041551200 : ℕ) : ℚ)) (((2066035355155033 : ℤ) : ℚ) / ((485721041551200 : ℕ) : ℚ)) harmonic_cert_38
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_40 : harmonic 40 = ((2078178381193813 : ℤ) : ℚ) / ((485721041551200 : ℕ) : ℚ) := by
  exact harmonic_cert_step 39 (((2066035355155033 : ℤ) : ℚ) / ((485721041551200 : ℕ) : ℚ)) (((2078178381193813 : ℤ) : ℚ) / ((485721041551200 : ℕ) : ℚ)) harmonic_cert_39
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_41 : harmonic 41 = ((85691034670497533 : ℤ) : ℚ) / ((19914562703599200 : ℕ) : ℚ) := by
  exact harmonic_cert_step 40 (((2078178381193813 : ℤ) : ℚ) / ((485721041551200 : ℕ) : ℚ)) (((85691034670497533 : ℤ) : ℚ) / ((19914562703599200 : ℕ) : ℚ)) harmonic_cert_40
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_42 : harmonic 42 = ((12309312989335019 : ℤ) : ℚ) / ((2844937529085600 : ℕ) : ℚ) := by
  exact harmonic_cert_step 41 (((85691034670497533 : ℤ) : ℚ) / ((19914562703599200 : ℕ) : ℚ)) (((12309312989335019 : ℤ) : ℚ) / ((2844937529085600 : ℕ) : ℚ)) harmonic_cert_41
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_43 : harmonic 43 = ((532145396070491417 : ℤ) : ℚ) / ((122332313750680800 : ℕ) : ℚ) := by
  exact harmonic_cert_step 42 (((12309312989335019 : ℤ) : ℚ) / ((2844937529085600 : ℕ) : ℚ)) (((532145396070491417 : ℤ) : ℚ) / ((122332313750680800 : ℕ) : ℚ)) harmonic_cert_42
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_44 : harmonic 44 = ((5884182435213075787 : ℤ) : ℚ) / ((1345655451257488800 : ℕ) : ℚ) := by
  exact harmonic_cert_step 43 (((532145396070491417 : ℤ) : ℚ) / ((122332313750680800 : ℕ) : ℚ)) (((5884182435213075787 : ℤ) : ℚ) / ((1345655451257488800 : ℕ) : ℚ)) harmonic_cert_43
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_45 : harmonic 45 = ((5914085889685464427 : ℤ) : ℚ) / ((1345655451257488800 : ℕ) : ℚ) := by
  exact harmonic_cert_step 44 (((5884182435213075787 : ℤ) : ℚ) / ((1345655451257488800 : ℕ) : ℚ)) (((5914085889685464427 : ℤ) : ℚ) / ((1345655451257488800 : ℕ) : ℚ)) harmonic_cert_44
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_46 : harmonic 46 = ((5943339269060627227 : ℤ) : ℚ) / ((1345655451257488800 : ℕ) : ℚ) := by
  exact harmonic_cert_step 45 (((5914085889685464427 : ℤ) : ℚ) / ((1345655451257488800 : ℕ) : ℚ)) (((5943339269060627227 : ℤ) : ℚ) / ((1345655451257488800 : ℕ) : ℚ)) harmonic_cert_45
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_47 : harmonic 47 = ((280682601097106968469 : ℤ) : ℚ) / ((63245806209101973600 : ℕ) : ℚ) := by
  exact harmonic_cert_step 46 (((5943339269060627227 : ℤ) : ℚ) / ((1345655451257488800 : ℕ) : ℚ)) (((280682601097106968469 : ℤ) : ℚ) / ((63245806209101973600 : ℕ) : ℚ)) harmonic_cert_46
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_48 : harmonic 48 = ((282000222059796592919 : ℤ) : ℚ) / ((63245806209101973600 : ℕ) : ℚ) := by
  exact harmonic_cert_step 47 (((280682601097106968469 : ℤ) : ℚ) / ((63245806209101973600 : ℕ) : ℚ)) (((282000222059796592919 : ℤ) : ℚ) / ((63245806209101973600 : ℕ) : ℚ)) harmonic_cert_47
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_49 : harmonic 49 = ((13881256687139135026631 : ℤ) : ℚ) / ((3099044504245996706400 : ℕ) : ℚ) := by
  exact harmonic_cert_step 48 (((282000222059796592919 : ℤ) : ℚ) / ((63245806209101973600 : ℕ) : ℚ)) (((13881256687139135026631 : ℤ) : ℚ) / ((3099044504245996706400 : ℕ) : ℚ)) harmonic_cert_48
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_50 : harmonic 50 = ((13943237577224054960759 : ℤ) : ℚ) / ((3099044504245996706400 : ℕ) : ℚ) := by
  exact harmonic_cert_step 49 (((13881256687139135026631 : ℤ) : ℚ) / ((3099044504245996706400 : ℕ) : ℚ)) (((13943237577224054960759 : ℤ) : ℚ) / ((3099044504245996706400 : ℕ) : ℚ)) harmonic_cert_49
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_51 : harmonic 51 = ((14004003155738682347159 : ℤ) : ℚ) / ((3099044504245996706400 : ℕ) : ℚ) := by
  exact harmonic_cert_step 50 (((13943237577224054960759 : ℤ) : ℚ) / ((3099044504245996706400 : ℕ) : ℚ)) (((14004003155738682347159 : ℤ) : ℚ) / ((3099044504245996706400 : ℕ) : ℚ)) harmonic_cert_50
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_52 : harmonic 52 = ((14063600165435720745359 : ℤ) : ℚ) / ((3099044504245996706400 : ℕ) : ℚ) := by
  exact harmonic_cert_step 51 (((14004003155738682347159 : ℤ) : ℚ) / ((3099044504245996706400 : ℕ) : ℚ)) (((14063600165435720745359 : ℤ) : ℚ) / ((3099044504245996706400 : ℕ) : ℚ)) harmonic_cert_51
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_53 : harmonic 53 = ((748469853272339196210427 : ℤ) : ℚ) / ((164249358725037825439200 : ℕ) : ℚ) := by
  exact harmonic_cert_step 52 (((14063600165435720745359 : ℤ) : ℚ) / ((3099044504245996706400 : ℕ) : ℚ)) (((748469853272339196210427 : ℤ) : ℚ) / ((164249358725037825439200 : ℕ) : ℚ)) harmonic_cert_52
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_54 : harmonic 54 = ((250503836021181200128409 : ℤ) : ℚ) / ((54749786241679275146400 : ℕ) : ℚ) := by
  exact harmonic_cert_step 53 (((748469853272339196210427 : ℤ) : ℚ) / ((164249358725037825439200 : ℕ) : ℚ)) (((250503836021181200128409 : ℤ) : ℚ) / ((54749786241679275146400 : ℕ) : ℚ)) harmonic_cert_53
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_55 : harmonic 55 = ((251499286680120823312889 : ℤ) : ℚ) / ((54749786241679275146400 : ℕ) : ℚ) := by
  exact harmonic_cert_step 54 (((250503836021181200128409 : ℤ) : ℚ) / ((54749786241679275146400 : ℕ) : ℚ)) (((251499286680120823312889 : ℤ) : ℚ) / ((54749786241679275146400 : ℕ) : ℚ)) harmonic_cert_54
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_56 : harmonic 56 = ((252476961434436524654789 : ℤ) : ℚ) / ((54749786241679275146400 : ℕ) : ℚ) := by
  exact harmonic_cert_step 55 (((251499286680120823312889 : ℤ) : ℚ) / ((54749786241679275146400 : ℕ) : ℚ)) (((252476961434436524654789 : ℤ) : ℚ) / ((54749786241679275146400 : ℕ) : ℚ)) harmonic_cert_55
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_57 : harmonic 57 = ((253437484000080020709989 : ℤ) : ℚ) / ((54749786241679275146400 : ℕ) : ℚ) := by
  exact harmonic_cert_step 56 (((252476961434436524654789 : ℤ) : ℚ) / ((54749786241679275146400 : ℕ) : ℚ)) (((253437484000080020709989 : ℤ) : ℚ) / ((54749786241679275146400 : ℕ) : ℚ)) harmonic_cert_56
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_58 : harmonic 58 = ((254381445831833111660789 : ℤ) : ℚ) / ((54749786241679275146400 : ℕ) : ℚ) := by
  exact harmonic_cert_step 57 (((253437484000080020709989 : ℤ) : ℚ) / ((54749786241679275146400 : ℕ) : ℚ)) (((254381445831833111660789 : ℤ) : ℚ) / ((54749786241679275146400 : ℕ) : ℚ)) harmonic_cert_57
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_59 : harmonic 59 = ((15063255090319832863132951 : ℤ) : ℚ) / ((3230237388259077233637600 : ℕ) : ℚ) := by
  exact harmonic_cert_step 58 (((254381445831833111660789 : ℤ) : ℚ) / ((54749786241679275146400 : ℕ) : ℚ)) (((15063255090319832863132951 : ℤ) : ℚ) / ((3230237388259077233637600 : ℕ) : ℚ)) harmonic_cert_58
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_60 : harmonic 60 = ((15117092380124150817026911 : ℤ) : ℚ) / ((3230237388259077233637600 : ℕ) : ℚ) := by
  exact harmonic_cert_step 59 (((15063255090319832863132951 : ℤ) : ℚ) / ((3230237388259077233637600 : ℕ) : ℚ)) (((15117092380124150817026911 : ℤ) : ℚ) / ((3230237388259077233637600 : ℕ) : ℚ)) harmonic_cert_59
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_61 : harmonic 61 = ((925372872575832277072279171 : ℤ) : ℚ) / ((197044480683803711251893600 : ℕ) : ℚ) := by
  exact harmonic_cert_step 60 (((15117092380124150817026911 : ℤ) : ℚ) / ((3230237388259077233637600 : ℕ) : ℚ)) (((925372872575832277072279171 : ℤ) : ℚ) / ((197044480683803711251893600 : ℕ) : ℚ)) harmonic_cert_60
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_62 : harmonic 62 = ((928551009361054917576341971 : ℤ) : ℚ) / ((197044480683803711251893600 : ℕ) : ℚ) := by
  exact harmonic_cert_step 61 (((925372872575832277072279171 : ℤ) : ℚ) / ((197044480683803711251893600 : ℕ) : ℚ)) (((928551009361054917576341971 : ℤ) : ℚ) / ((197044480683803711251893600 : ℕ) : ℚ)) harmonic_cert_61
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_63 : harmonic 63 = ((310559566510213034489743057 : ℤ) : ℚ) / ((65681493561267903750631200 : ℕ) : ℚ) := by
  exact harmonic_cert_step 62 (((928551009361054917576341971 : ℤ) : ℚ) / ((197044480683803711251893600 : ℕ) : ℚ)) (((310559566510213034489743057 : ℤ) : ℚ) / ((65681493561267903750631200 : ℕ) : ℚ)) harmonic_cert_62
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_64 : harmonic 64 = ((623171679694215690971693339 : ℤ) : ℚ) / ((131362987122535807501262400 : ℕ) : ℚ) := by
  exact harmonic_cert_step 63 (((310559566510213034489743057 : ℤ) : ℚ) / ((65681493561267903750631200 : ℕ) : ℚ)) (((623171679694215690971693339 : ℤ) : ℚ) / ((131362987122535807501262400 : ℕ) : ℚ)) harmonic_cert_63
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_65 : harmonic 65 = ((625192648726870088010174299 : ℤ) : ℚ) / ((131362987122535807501262400 : ℕ) : ℚ) := by
  exact harmonic_cert_step 64 (((623171679694215690971693339 : ℤ) : ℚ) / ((131362987122535807501262400 : ℕ) : ℚ)) (((625192648726870088010174299 : ℤ) : ℚ) / ((131362987122535807501262400 : ℕ) : ℚ)) harmonic_cert_64
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_66 : harmonic 66 = ((209060999005535159677640233 : ℤ) : ℚ) / ((43787662374178602500420800 : ℕ) : ℚ) := by
  exact harmonic_cert_step 65 (((625192648726870088010174299 : ℤ) : ℚ) / ((131362987122535807501262400 : ℕ) : ℚ)) (((209060999005535159677640233 : ℤ) : ℚ) / ((43787662374178602500420800 : ℕ) : ℚ)) harmonic_cert_65
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_67 : harmonic 67 = ((14050874595745034300902316411 : ℤ) : ℚ) / ((2933773379069966367528193600 : ℕ) : ℚ) := by
  exact harmonic_cert_step 66 (((209060999005535159677640233 : ℤ) : ℚ) / ((43787662374178602500420800 : ℕ) : ℚ)) (((14050874595745034300902316411 : ℤ) : ℚ) / ((2933773379069966367528193600 : ℕ) : ℚ)) harmonic_cert_66
    (by norm_num <;> decide +kernel)

theorem harmonic_cert_68 : harmonic 68 = ((14094018321907827923954201611 : ℤ) : ℚ) / ((2933773379069966367528193600 : ℕ) : ℚ) := by
  exact harmonic_cert_step 67 (((14050874595745034300902316411 : ℤ) : ℚ) / ((2933773379069966367528193600 : ℕ) : ℚ)) (((14094018321907827923954201611 : ℤ) : ℚ) / ((2933773379069966367528193600 : ℕ) : ℚ)) harmonic_cert_67
    (by norm_num <;> decide +kernel)

theorem not_bad_three_6 : ¬ Bad 3 6 := by
  intro h
  have hd := bad_fraction_num (by decide : Nat.Prime 3)
    (a := 49) (b := 20) (by decide) h harmonic_cert_6
  exact (by decide : ¬ (3 : ℕ) ∣ 49) hd

theorem not_bad_three_8 : ¬ Bad 3 8 := by
  intro h
  have hd := bad_fraction_num (by decide : Nat.Prime 3)
    (a := 761) (b := 280) (by decide) h harmonic_cert_8
  exact (by decide : ¬ (3 : ℕ) ∣ 761) hd

theorem not_bad_three_21 : ¬ Bad 3 21 := by
  intro h
  have hd := bad_fraction_num (by decide : Nat.Prime 3)
    (a := 18858053) (b := 5173168) (by decide) h harmonic_cert_21
  exact (by decide : ¬ (3 : ℕ) ∣ 18858053) hd

theorem not_bad_three_23 : ¬ Bad 3 23 := by
  intro h
  have hd := bad_fraction_num (by decide : Nat.Prime 3)
    (a := 444316699) (b := 118982864) (by decide) h harmonic_cert_23
  exact (by decide : ¬ (3 : ℕ) ∣ 444316699) hd

theorem not_bad_three_66 : ¬ Bad 3 66 := by
  intro h
  have hd := bad_fraction_num (by decide : Nat.Prime 3)
    (a := 209060999005535159677640233) (b := 43787662374178602500420800) (by decide) h harmonic_cert_66
  exact (by decide : ¬ (3 : ℕ) ∣ 209060999005535159677640233) hd

theorem not_bad_three_67 : ¬ Bad 3 67 := by
  intro h
  have hd := bad_fraction_num (by decide : Nat.Prime 3)
    (a := 14050874595745034300902316411) (b := 2933773379069966367528193600) (by decide) h harmonic_cert_67
  exact (by decide : ¬ (3 : ℕ) ∣ 14050874595745034300902316411) hd

theorem not_bad_three_68 : ¬ Bad 3 68 := by
  intro h
  have hd := bad_fraction_num (by decide : Nat.Prime 3)
    (a := 14094018321907827923954201611) (b := 2933773379069966367528193600) (by decide) h harmonic_cert_68
  exact (by decide : ¬ (3 : ℕ) ∣ 14094018321907827923954201611) hd

-- A bad positive index must have a bad parent.  Only children of
-- 0, 2, 7 and 22 can therefore require an arithmetic certificate.
theorem bad_three {m : ℕ} (h : Bad 3 m) : m = 0 ∨ m = 2 ∨ m = 7 ∨ m = 22 := by
  refine (@Nat.strong_induction_on (fun j => Bad 3 j → j = 0 ∨ j = 2 ∨ j = 7 ∨ j = 22) m ?_) h
  intro j ih hj
  by_cases hj0 : j = 0
  · exact Or.inl hj0
  have hparent := bad_parent (by decide : Nat.Prime 3) hj
  have hlt : j / 3 < j := Nat.div_lt_self (Nat.pos_of_ne_zero hj0) (by decide)
  rcases ih (j / 3) hlt hparent with h0 | h2 | h7 | h22
  · have hc : j = 1 ∨ j = 2 := by omega
    rcases hc with he | he
    · rw [he] at hj
      exact False.elim (not_bad_one 3 (by decide) hj)
    · exact Or.inr (Or.inl he)
  · have hc : j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases hc with he | he | he
    · rw [he] at hj
      exact False.elim (not_bad_three_6 hj)
    · exact Or.inr (Or.inr (Or.inl he))
    · rw [he] at hj
      exact False.elim (not_bad_three_8 hj)
  · have hc : j = 21 ∨ j = 22 ∨ j = 23 := by omega
    rcases hc with he | he | he
    · rw [he] at hj
      exact False.elim (not_bad_three_21 hj)
    · exact Or.inr (Or.inr (Or.inr he))
    · rw [he] at hj
      exact False.elim (not_bad_three_23 hj)
  · have hc : j = 66 ∨ j = 67 ∨ j = 68 := by omega
    rcases hc with he | he | he
    · rw [he] at hj
      exact False.elim (not_bad_three_66 hj)
    · rw [he] at hj
      exact False.elim (not_bad_three_67 hj)
    · rw [he] at hj
      exact False.elim (not_bad_three_68 hj)

theorem table_three : ∀ j : Fin 69, Bad 3 j.val → j.val = 0 ∨ j.val = 2 ∨ j.val = 7 ∨ j.val = 22 := by
  intro j h
  exact bad_three h

def S (p R : ℕ) : Finset ℕ := (range R).filter (Bad p)
def B (p R : ℕ) : ℕ := (S p R).card
def Block (p t : ℕ) : Finset ℕ := (range p).filter (fun j => Bad p (p*t+j))
def C (p : ℕ) : ℕ := (p+3)/3
def rho : ℚ := 3/7

theorem memS {p R x : ℕ} : x ∈ S p R ↔ x < R ∧ Bad p x := by
  simp [S]
theorem memBlock {p t j : ℕ} : j ∈ Block p t ↔ j < p ∧ Bad p (p*t+j) := by
  simp [Block]
theorem B_mono (p : ℕ) {R T : ℕ} (h : R ≤ T) : B p R ≤ B p T := by
  apply card_le_card
  intro x hx
  exact memS.mpr ⟨lt_of_lt_of_le (memS.mp hx).1 h,(memS.mp hx).2⟩

theorem B_simple {p R : ℕ} (hp : p.Prime) (hR : 2 ≤ R) : B p R ≤ R-1 := by
  have hs : S p R ⊆ (range R).erase 1 := by
    intro x hx
    obtain ⟨hxl,hxb⟩ := memS.mp hx
    apply mem_erase.mpr
    refine ⟨?_,mem_range.mpr hxl⟩
    intro he
    subst x
    exact not_bad_one p hp hxb
  have h := card_le_card hs
  rw [card_erase_of_mem (mem_range.mpr (by omega : 1 < R)),card_range] at h
  exact h

theorem shift_card (s : Finset ℕ) (a : ℕ) : (s.image (fun x => x+a)).card = s.card := by
  apply card_image_of_injective s
  intro x y h
  change x + a = y + a at h
  exact Nat.add_right_cancel h

theorem B_half {p R : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hR : 2 ≤ R) : 2*B p R ≤ R := by
  let s := S p R
  let t := s.image (fun x => x+1)
  have hct : t.card = s.card := shift_card s 1
  have hd : Disjoint s t := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hy,hyx⟩ := mem_image.mp hy
    have hb := no_adj hp (memS.mp hy).2
    rw [hyx] at hb
    exact hb (memS.mp hx).2
  have hs : s ∪ t ⊆ (range (R+1)).erase 2 := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨hl,hb⟩ := memS.mp hx
      apply mem_erase.mpr
      refine ⟨?_,mem_range.mpr (by omega)⟩
      intro he
      subst x
      exact not_bad_two hp h5 hb
    · obtain ⟨y,hy,he⟩ := mem_image.mp hx
      obtain ⟨hl,hb⟩ := memS.mp hy
      apply mem_erase.mpr
      refine ⟨?_,mem_range.mpr (by omega)⟩
      intro hx2
      have hy1 : y=1 := by omega
      subst y
      exact not_bad_one p hp hb
  have hc := card_le_card hs
  rw [card_erase_of_mem (mem_range.mpr (by omega : 2 < R+1)),card_range,card_union_of_disjoint hd,hct] at hc
  change 2*s.card ≤ R
  omega

theorem B_small_three {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : B p 3 ≤ 1 := by
  have hs : S p 3 ⊆ ({0} : Finset ℕ) := by
    intro x hx
    obtain ⟨hl,hb⟩ := memS.mp hx
    interval_cases x
    · simp
    · exact False.elim (not_bad_one p hp hb)
    · exact False.elim (not_bad_two hp h5 hb)
  simpa [B] using card_le_card hs

theorem three_shifts (s : Finset ℕ) (L : ℕ)
    (hl : ∀ x∈s, x < L) (ha : ∀ x∈s, x+1∉s)
    (hu : ∀ x∈s, ∀ y∈s, x+2∈s → y+2∈s → x=y) : 3*s.card ≤ L+3 := by
  let s1 := s.image (fun x => x+1)
  let s2 := s.image (fun x => x+2)
  have hc1 : s1.card = s.card := shift_card s 1
  have hc2 : s2.card = s.card := shift_card s 2
  have hd : Disjoint s s1 := by
    apply disjoint_left.mpr
    intro x hx hx1
    obtain ⟨y,hy,he⟩ := mem_image.mp hx1
    exact ha y hy (by simpa only [he] using hx)
  have hd12 : Disjoint s1 s2 := by
    apply disjoint_left.mpr
    intro x hx1 hx2
    obtain ⟨y,hy,he⟩ := mem_image.mp hx1
    obtain ⟨z,hz,he'⟩ := mem_image.mp hx2
    have hyz : y=z+1 := by omega
    exact ha z hz (by simpa only [← hyz] using hy)
  have hi : ((s∪s1)∩s2).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxU,hx2⟩ := mem_inter.mp hx
    obtain ⟨hyU,hy2⟩ := mem_inter.mp hy
    have hx0 : x∈s := (mem_union.mp hxU).resolve_right (fun h => (disjoint_left.mp hd12) h hx2)
    have hy0 : y∈s := (mem_union.mp hyU).resolve_right (fun h => (disjoint_left.mp hd12) h hy2)
    obtain ⟨u,hu0,heu⟩ := mem_image.mp hx2
    obtain ⟨v,hv0,hev⟩ := mem_image.mp hy2
    have he := hu u hu0 v hv0 (by simpa only [heu] using hx0) (by simpa only [hev] using hy0)
    omega
  have hsub : (s∪s1)∪s2 ⊆ range (L+2) := by
    intro x hx
    apply mem_range.mpr
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · have := hl x hx; omega
      · obtain ⟨y,hy,he⟩ := mem_image.mp hx
        have := hl y hy; omega
    · obtain ⟨y,hy,he⟩ := mem_image.mp hx
      have := hl y hy; omega
  have hcard := card_le_card hsub
  rw [card_range] at hcard
  have he := card_union_add_card_inter (s∪s1) s2
  rw [card_union_of_disjoint hd,hc1,hc2] at he
  omega

theorem gap_unique {p t x y : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hx : x < p) (hy : y < p) (h1 : p ∣ 2*(p*t+x)+3) (h2 : p ∣ 2*(p*t+y)+3) : x=y := by
  have hp2 : ¬ p ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have aux : ∀ a b : ℕ, a < b → b < p → p ∣ 2*(p*t+a)+3 → p ∣ 2*(p*t+b)+3 → False := by
    intro a b hab hb ha hb'
    have hd := Nat.dvd_sub hb' ha
    have he : 2*(p*t+b)+3-(2*(p*t+a)+3) = 2*(b-a) := by omega
    rw [he] at hd
    have hba := (hp.dvd_mul.mp hd).resolve_left hp2
    have hle := Nat.le_of_dvd (by omega : 0 < b-a) hba
    omega
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim (aux x y h hy h1 h2)
  · exact h
  · exact False.elim (aux y x h hx h2 h1)

theorem block_bound {p t : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : (Block p t).card ≤ C p := by
  have hh := three_shifts (Block p t) p (fun x hx => (memBlock.mp hx).1) (by
    intro x hx hx'
    exact no_adj hp (memBlock.mp hx).2 (by simpa [Nat.add_assoc] using (memBlock.mp hx').2)) (by
    intro x hx y hy hx' hy'
    have hxg := gap_two hp (memBlock.mp hx).2 (by simpa [Nat.add_assoc] using (memBlock.mp hx').2)
    have hyg := gap_two hp (memBlock.mp hy).2 (by simpa [Nat.add_assoc] using (memBlock.mp hy').2)
    exact gap_unique hp h5 (memBlock.mp hx).1 (memBlock.mp hy).1 hxg hyg)
  unfold C
  omega

theorem C_ratio {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : (C p : ℚ) ≤ rho*(p:ℚ) := by
  have hc : 7*C p ≤ 3*p := by
    unfold C
    by_cases h : p ≤ 10
    · interval_cases p <;>
        (first
        | decide
        | exact False.elim ((by decide : ¬ Nat.Prime 6) hp)
        | exact False.elim ((by decide : ¬ Nat.Prime 9) hp))
    · omega
  unfold rho
  have hh : (7:ℚ)*(C p : ℚ) ≤ 3*(p:ℚ) := by exact_mod_cast hc
  linarith

theorem B_step {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (R : ℕ) : B p (p*R) ≤ C p * B p R := by
  let f := fun t : ℕ => (Block p t).image (fun j => p*t+j)
  have hs : S p (p*R) ⊆ (S p R).biUnion f := by
    intro x hx
    obtain ⟨hlt,hb⟩ := memS.mp hx
    have hq : x/p < R := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [Nat.mul_comm] using hlt)
    have hr : x%p < p := Nat.mod_lt _ hp.pos
    have he : p*(x/p)+x%p=x := Nat.div_add_mod x p
    apply mem_biUnion.mpr
    refine ⟨x/p,memS.mpr ⟨hq,bad_parent hp hb⟩,mem_image.mpr ⟨x%p,?_,he⟩⟩
    exact memBlock.mpr ⟨hr,by simpa only [he] using hb⟩
  calc
    B p (p*R) ≤ ((S p R).biUnion f).card := card_le_card hs
    _ ≤ ∑ t ∈ S p R, (f t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ S p R, C p := by
      apply sum_le_sum
      intro t ht
      exact le_trans card_image_le (block_bound hp h5)
    _ = C p * B p R := by simp [B,Nat.mul_comm]

theorem B_power {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (s R : ℕ) : B p (p^s*R) ≤ C p^s * B p R := by
  induction s with
  | zero => simp
  | succ s ih =>
    calc
      B p (p^(s+1)*R) = B p (p*(p^s*R)) := by rw [pow_succ',mul_assoc]
      _ ≤ C p * B p (p^s*R) := B_step hp h5 _
      _ ≤ C p * (C p^s * B p R) := Nat.mul_le_mul_left _ ih
      _ = C p^(s+1)*B p R := by rw [pow_succ',mul_assoc]

theorem B_bound {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (s R : ℕ) :
    B p R ≤ C p^s * B p (R/p^s+1) := by
  have hpos : 0 < p^s := pow_pos hp.pos _
  have hmod := Nat.mod_lt R hpos
  have he := Nat.div_add_mod R (p^s)
  have hlt : R ≤ p^s*(R/p^s+1) := by rw [Nat.mul_add,mul_one]; omega
  exact le_trans (B_mono p hlt) (B_power hp h5 s _)

theorem B_density {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (s R : ℕ) (hR : p^s ≤ R) :
    (B p R : ℚ) ≤ rho^s * (R:ℚ) := by
  have hpos : 0 < p^s := pow_pos hp.pos _
  have hq : 1 ≤ R/p^s := Nat.div_pos hR hpos
  have hB := B_bound hp h5 s R
  have hB' := B_simple hp (by omega : 2 ≤ R/p^s+1)
  have hB'' : B p (R/p^s+1) ≤ R/p^s := by omega
  have hBq : (B p (R/p^s+1):ℚ) ≤ ((R/p^s:ℕ):ℚ) := by exact_mod_cast hB''
  have hrho : 0 ≤ rho := by norm_num [rho]
  have hC : (C p:ℚ)^s ≤ rho^s*(p:ℚ)^s := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (C_ratio hp h5) _
  have hdiv : (p:ℚ)^s * ((R/p^s : ℕ):ℚ) ≤ (R:ℚ) := by
    exact_mod_cast (show p^s*(R/p^s) ≤ R by rw [Nat.mul_comm]; exact Nat.div_mul_le_self R (p^s))
  calc
    (B p R : ℚ) ≤ (C p:ℚ)^s*(B p (R/p^s+1):ℚ) := by exact_mod_cast hB
    _ ≤ (rho^s*(p:ℚ)^s)*((R/p^s:ℕ):ℚ) := mul_le_mul hC hBq (by positivity) (by positivity)
    _ = rho^s*((p:ℚ)^s*((R/p^s:ℕ):ℚ)) := by ring
    _ ≤ rho^s*(R:ℚ) := by gcongr

theorem B_density_mid {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (s R : ℕ) (hR : 2*p^s ≤ R) :
    (B p R : ℚ) ≤ (2/3:ℚ)*rho^s*(R:ℚ) := by
  have hpos : 0 < p^s := pow_pos hp.pos _
  have hq : 2 ≤ R/p^s := (Nat.le_div_iff_mul_le hpos).mpr hR
  have hB := B_bound hp h5 s R
  have hsmall : 3*B p (R/p^s+1) ≤ 2*(R/p^s) := by
    by_cases h : R/p^s=2
    · rw [h]
      change 3 * B p 3 ≤ 4
      calc
        3 * B p 3 ≤ 3 * 1 := Nat.mul_le_mul_left 3 (B_small_three hp h5)
        _ ≤ 4 := by decide
    · have := B_half hp h5 (by omega : 2 ≤ R/p^s+1)
      omega
  have hsmallq : (B p (R/p^s+1):ℚ) ≤ (2/3:ℚ)*((R/p^s:ℕ):ℚ) := by
    have hh : (3:ℚ)*(B p (R/p^s+1):ℚ) ≤ 2*((R/p^s:ℕ):ℚ) := by exact_mod_cast hsmall
    linarith
  have hrho : 0 ≤ rho := by norm_num [rho]
  have hC : (C p:ℚ)^s ≤ rho^s*(p:ℚ)^s := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (C_ratio hp h5) _
  have hdiv : (p:ℚ)^s * ((R/p^s : ℕ):ℚ) ≤ (R:ℚ) := by
    exact_mod_cast (show p^s*(R/p^s) ≤ R by rw [Nat.mul_comm]; exact Nat.div_mul_le_self R (p^s))
  calc
    (B p R : ℚ) ≤ (C p:ℚ)^s*(B p (R/p^s+1):ℚ) := by exact_mod_cast hB
    _ ≤ (rho^s*(p:ℚ)^s)*((2/3:ℚ)*((R/p^s:ℕ):ℚ)) := mul_le_mul hC hsmallq (by positivity) (by positivity)
    _ = (2/3:ℚ)*rho^s*((p:ℚ)^s*((R/p^s:ℕ):ℚ)) := by ring
    _ ≤ (2/3:ℚ)*rho^s*(R:ℚ) := by gcongr

theorem B_two_le (R : ℕ) : B 2 R ≤ 1 := by
  have hs : S 2 R ⊆ ({0} : Finset ℕ) := by
    intro x hx
    simp [bad_two (memS.mp hx).2]
  simpa [B] using card_le_card hs
theorem B_three_le (R : ℕ) : B 3 R ≤ 4 := by
  have hs : S 3 R ⊆ ({0,2,7,22} : Finset ℕ) := by
    intro x hx
    simpa using bad_three (memS.mp hx).2
  have hc : ({0,2,7,22} : Finset ℕ).card = 4 := by decide
  simpa only [B,hc] using card_le_card hs

theorem B_three_seven {R : ℕ} (hR : R ≤ 7) : B 3 R ≤ 2 := by
  have hs : S 3 R ⊆ ({0,2} : Finset ℕ) := by
    intro x hx
    obtain ⟨hl,hb⟩ := memS.mp hx
    rcases bad_three hb with h|h|h|h
    · simp [h]
    · simp [h]
    · omega
    · omega
  have hc : ({0,2} : Finset ℕ).card = 2 := by decide
  simpa only [B,hc] using card_le_card hs

theorem B_three_twenty_two {R : ℕ} (hR : R ≤ 22) : B 3 R ≤ 3 := by
  have hs : S 3 R ⊆ ({0,2,7} : Finset ℕ) := by
    intro x hx
    obtain ⟨hl,hb⟩ := memS.mp hx
    rcases bad_three hb with h|h|h|h
    · simp [h]
    · simp [h]
    · simp [h]
    · omega
  have hc : ({0,2,7} : Finset ℕ).card = 3 := by decide
  simpa only [B,hc] using card_le_card hs

theorem B_three_even {R : ℕ} (hR : 2 ≤ R) (he : 2∣R) : 2*B 3 R ≤ R := by
  by_cases h : 8 ≤ R
  · have := B_three_le R; omega
  · by_cases h' : R=2
    · subst R; decide +kernel
    · have := B_three_seven (by omega : R ≤ 7)
      obtain ⟨k,hk⟩ := he
      omega
theorem B_three_last_one {R : ℕ} (hR : 5 ≤ R) : 5*B 3 R ≤ 2*R := by
  by_cases h : R ≤ 7
  · have := B_three_seven h; omega
  · by_cases h' : R ≤ 22
    · have := B_three_twenty_two h'; omega
    · have := B_three_le R; omega
theorem B_three_mid_one {R : ℕ} (hR : 10 ≤ R) : 10*B 3 R ≤ 3*R := by
  by_cases h : R ≤ 22
  · have := B_three_twenty_two h; omega
  · have := B_three_le R; omega

theorem rho_pos : 0 < rho := by norm_num [rho]
theorem rho_le : rho ≤ 1 := by norm_num [rho]
theorem rho_pow_nonneg (i : ℕ) : 0 ≤ rho^i := pow_nonneg (le_of_lt rho_pos) _

def Above (s : Finset ℕ) (p : ℕ) : Finset ℕ := s.filter (fun q => p < q)
def Below (s : Finset ℕ) (p : ℕ) : Finset ℕ := s.filter (fun q => q < p)
def rank (s : Finset ℕ) (p : ℕ) : ℕ := (Above s p).card

theorem above_mem {s : Finset ℕ} {p q : ℕ} : q∈Above s p ↔ q∈s ∧ p < q := by simp [Above]
theorem below_mem {s : Finset ℕ} {p q : ℕ} : q∈Below s p ↔ q∈s ∧ q < p := by simp [Below]
theorem rank_partition {s : Finset ℕ} {p : ℕ} (hp : p∈s) : rank s p+(Below s p).card+1=s.card := by
  have he : Above s p ∪ Below s p = s.erase p := by
    ext q
    simp only [mem_union,above_mem,below_mem,mem_erase]
    constructor
    · rintro (⟨hq,hlt⟩|⟨hq,hlt⟩) <;> exact ⟨by omega,hq⟩
    · rintro ⟨hne,hq⟩
      rcases lt_or_gt_of_ne hne with h|h
      · exact Or.inr ⟨hq,h⟩
      · exact Or.inl ⟨hq,h⟩
  have hd : Disjoint (Above s p) (Below s p) := by
    apply disjoint_left.mpr
    intro q h1 h2
    have := (above_mem.mp h1).2
    have := (below_mem.mp h2).2
    omega
  have h := congrArg Finset.card he
  rw [card_union_of_disjoint hd,card_erase_of_mem hp] at h
  have hpos : 0 < s.card := card_pos.mpr ⟨p,hp⟩
  unfold rank
  omega
theorem rank_lt {s : Finset ℕ} {p : ℕ} (hp : p∈s) : rank s p < s.card := by
  have := rank_partition hp
  omega
theorem rank_has_smaller {s : Finset ℕ} {p : ℕ} (hp : p∈s) (hi : rank s p+1 < s.card) : ∃ q∈s, q < p := by
  have h := rank_partition hp
  have hc : 0 < (Below s p).card := by omega
  obtain ⟨q,hq⟩ := card_pos.mp hc
  exact ⟨q,(below_mem.mp hq).1,(below_mem.mp hq).2⟩
theorem rank_mono {s : Finset ℕ} {p q : ℕ} (hq : q∈s) (hpq : p < q) : rank s q < rank s p := by
  have hs : Above s q ⊆ Above s p := by
    intro x hx
    exact above_mem.mpr ⟨(above_mem.mp hx).1,lt_trans hpq (above_mem.mp hx).2⟩
  have hne : Above s q ≠ Above s p := by
    intro he
    have h : q∈Above s p := above_mem.mpr ⟨hq,hpq⟩
    rw [← he] at h
    exact (lt_irrefl q) (above_mem.mp h).2
  exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hne⟩)
theorem rank_inj (s : Finset ℕ) : Set.InjOn (rank s) (s : Set ℕ) := by
  intro p hp q hq he
  rcases lt_trichotomy p q with h|h|h
  · have := rank_mono hq h; omega
  · exact h
  · have := rank_mono hp h; omega
theorem rank_image (s : Finset ℕ) : s.image (rank s) = range s.card := by
  have hs : s.image (rank s) ⊆ range s.card := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (rank_lt hp)
  apply eq_of_subset_of_card_le hs
  rw [card_range,card_image_of_injOn (rank_inj s)]
theorem rank_sum (s : Finset ℕ) (f : ℕ→ℚ) :
    (∑ p ∈ s, f (rank s p)) = ∑ i ∈ range s.card, f i := by
  rw [← rank_image s,sum_image (rank_inj s)]

-- Part 3: bounds organized by prime factor rank and assembly by factorization.
def P (n p : ℕ) : ℕ := p^n.factorization p
def R (n p : ℕ) : ℕ := ∏ q ∈ n.primeFactors.erase p, P n q
theorem P_pos {n p : ℕ} (hp : p∈n.primeFactors) : 0 < P n p := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
theorem P_ge {n p : ℕ} (hp : p∈n.primeFactors) : p ≤ P n p := by
  have hfac : 1 ≤ n.factorization p := by
    have hs : p∈n.factorization.support := by simpa only [Nat.support_factorization] using hp
    have hz := Finsupp.mem_support_iff.mp hs
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hfac
  unfold P
  rw [hk,pow_add,pow_one]
  have hpos : 1 ≤ p^k := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  calc
    p = p*1 := by simp
    _ ≤ p*p^k := Nat.mul_le_mul_left p hpos
theorem R_pos (n p : ℕ) : 0 < R n p := by
  unfold R
  apply Finset.prod_pos
  intro q hq
  exact P_pos (mem_erase.mp hq).2
theorem factor_split {n p : ℕ} (hn : n≠0) (hp : p∈n.primeFactors) : n=P n p*R n p := by
  calc
    n = ∏ q ∈ n.primeFactors, P n q := Nat.prod_primeFactors_pow_factorization hn
    _ = ∏ q ∈ insert p (n.primeFactors.erase p), P n q := by rw [insert_erase hp]
    _ = P n p*R n p := by rw [prod_insert (notMem_erase p _)] <;> rfl
theorem quotient_R {n p : ℕ} (hn : n≠0) (hp : p∈n.primeFactors) : n/P n p=R n p := by
  have hpos := P_pos hp
  calc
    n/P n p = (P n p*R n p)/P n p := congrArg (fun t => t/P n p) (factor_split hn hp)
    _ = R n p := Nat.mul_div_cancel_left _ hpos
theorem lower_prod {n : ℕ} {s t : Finset ℕ} (hs : s⊆t) (ht : t⊆n.primeFactors) :
    (∏ q ∈ s, P n q) ≤ ∏ q ∈ t, P n q := by
  apply prod_le_prod_of_subset_of_one_le hs
  · intro q hq
    exact Nat.zero_le _
  · intro q hq _
    exact P_pos (ht hq)
theorem above_product {n p base : ℕ} (hbase : ∀ q∈Above n.primeFactors p, base ≤ q) :
    base^rank n.primeFactors p ≤ ∏ q ∈ Above n.primeFactors p, P n q := by
  calc
    base^rank n.primeFactors p = ∏ _q ∈ Above n.primeFactors p, base := by simp [rank]
    _ ≤ ∏ q ∈ Above n.primeFactors p, P n q := by
      apply Finset.prod_le_prod
      · intro q hq
        exact Nat.zero_le _
      · intro q hq
        exact le_trans (hbase q hq) (P_ge (above_mem.mp hq).1)
theorem R_lower {n p base : ℕ} (hbase : ∀ q∈Above n.primeFactors p, base ≤ q) :
    base^rank n.primeFactors p ≤ R n p := by
  apply le_trans (above_product hbase)
  apply lower_prod
  · intro q hq
    exact mem_erase.mpr ⟨ne_of_gt (above_mem.mp hq).2,(above_mem.mp hq).1⟩
  · exact fun q hq => (mem_erase.mp hq).2
theorem R_lower_mid {n p base : ℕ} (hbase : ∀ q∈Above n.primeFactors p, base ≤ q)
    (hbelow : ∃ q∈n.primeFactors, q < p) : 2*base^rank n.primeFactors p ≤ R n p := by
  obtain ⟨q,hq,hqp⟩ := hbelow
  have hq2 := (Nat.prime_of_mem_primeFactors hq).two_le
  have hqP := P_ge hq
  have hnot : q∉Above n.primeFactors p := by
    intro h
    have := (above_mem.mp h).2
    omega
  calc
    2*base^rank n.primeFactors p ≤ P n q*(∏ r ∈ Above n.primeFactors p, P n r) :=
      Nat.mul_le_mul (le_trans hq2 hqP) (above_product hbase)
    _ = ∏ r ∈ insert q (Above n.primeFactors p), P n r := by rw [prod_insert hnot]
    _ ≤ R n p := by
      apply lower_prod
      · intro r hr
        rcases mem_insert.mp hr with h|h
        · subst r
          exact mem_erase.mpr ⟨ne_of_lt hqp,hq⟩
        · exact mem_erase.mpr ⟨ne_of_gt (above_mem.mp h).2,(above_mem.mp h).1⟩
      · exact fun r hr => (mem_erase.mp hr).2
theorem R_even {n : ℕ} (h2 : 2∈n.primeFactors) : 2∣R n 3 := by
  have h2e : 2∈n.primeFactors.erase 3 := mem_erase.mpr ⟨by decide,h2⟩
  have hfac : 1 ≤ n.factorization 2 := by
    have hs : 2∈n.factorization.support := by simpa only [Nat.support_factorization] using h2
    have := Finsupp.mem_support_iff.mp hs
    omega
  have hP : 2∣P n 2 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hfac
    unfold P
    rw [hk,pow_add,pow_one]
    exact dvd_mul_right _ _
  exact dvd_trans hP (Finset.dvd_prod_of_mem (P n) h2e)
theorem rank_two {n : ℕ} (h2 : 2∈n.primeFactors) : rank n.primeFactors 2+1=n.primeFactors.card := by
  have he : Below n.primeFactors 2 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hlt := (below_mem.mp hq).2
    have hle := (Nat.prime_of_mem_primeFactors (below_mem.mp hq).1).two_le
    omega
  simpa [he] using rank_partition h2
theorem below_three {n : ℕ} : (Below n.primeFactors 3).card ≤ 1 := by
  have hs : Below n.primeFactors 3 ⊆ ({2} : Finset ℕ) := by
    intro q hq
    have hlt := (below_mem.mp hq).2
    have hle := (Nat.prime_of_mem_primeFactors (below_mem.mp hq).1).two_le
    simp
    omega
  simpa using card_le_card hs
theorem above_three_ge {n q : ℕ} (hq : q∈Above n.primeFactors 3) : 5 ≤ q := by
  have hlt := (above_mem.mp hq).2
  have hp := Nat.prime_of_mem_primeFactors (above_mem.mp hq).1
  by_contra! h
  have : q=4 := by omega
  subst q
  exact (by decide : ¬ Nat.Prime 4) hp

def W (d i : ℕ) : ℚ := if i=0 then 1/2 else if i+1=d then rho^i else if d=3 ∧ i=1 then 3/10 else (2/3)*rho^i
theorem W_mid {d i : ℕ} (hi : 0 < i) (hid : i+1 < d) : (2/3:ℚ)*rho^i ≤ W d i := by
  by_cases hex : d=3 ∧ i=1
  · obtain ⟨rfl,rfl⟩ := hex
    norm_num [W,rho]
  · simp [W,ne_of_gt hi,ne_of_lt hid,hex]
theorem sum_middle (t : ℕ) : ∑ i ∈ range t, (2/3:ℚ)*rho^(i+1) = (1/2:ℚ)*(1-rho^t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,ih]
    simp only [pow_succ]
    unfold rho
    ring
theorem sum_W (d : ℕ) (hd : 2 ≤ d) : ∑ i ∈ range d, W d i < 1 := by
  by_cases h3 : d=3
  · subst d
    decide +kernel
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hd
    have he : d=t+2 := by omega
    have h0 : W d 0=1/2 := by simp [W]
    have hl : W d (t+1)=rho^(t+1) := by simp [W,show t+1≠0 by omega,show t+1+1=d by omega]
    have hm : (∑ i ∈ range t, W d (i+1)) = ∑ i ∈ range t, (2/3:ℚ)*rho^(i+1) := by
      apply sum_congr rfl
      intro i hi
      have hil := mem_range.mp hi
      simp [W,show i+1≠0 by omega,show i+1+1≠d by omega,h3]
    rw [he,sum_range_succ,sum_range_succ']
    have hh : (∑ i ∈ range t, W (t+2) (i+1)) = ∑ i ∈ range t, (2/3:ℚ)*rho^(i+1) := by simpa only [he] using hm
    rw [hh,sum_middle]
    rw [show W (t+2) 0=1/2 by simpa only [he] using h0,
      show W (t+2) (t+1)=rho^(t+1) by simpa only [he] using hl,pow_succ]
    have hp : 0 < rho^t := pow_pos rho_pos _
    have hr : rho < (1/2:ℚ) := by norm_num [rho]
    nlinarith [mul_pos hp (sub_pos.mpr hr)]

theorem one_le_power (a : ℚ) (ha : 1 ≤ a) (t : ℕ) : 1 ≤ a^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ]
    calc
      (1:ℚ) = 1*1 := by ring
      _ ≤ a^t*a := mul_le_mul ih ha (by norm_num) (le_trans (by norm_num) ih)

theorem two_le_of_ne_zero_one {i : ℕ} (h0 : i ≠ 0) (h1 : i ≠ 1) : 2 ≤ i := by
  omega

theorem pow5_growth (i : ℕ) (hi : 2 ≤ i) : (4:ℚ) ≤ rho^i*(5:ℚ)^i := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hi
  rw [ht,← mul_pow,pow_add]
  have h1 : (1:ℚ) ≤ rho*5 := by norm_num [rho]
  have h2 : (1:ℚ) ≤ (rho*5)^t := one_le_power _ h1 t
  have h3 : (4:ℚ) ≤ (rho*5)^2 := by norm_num [rho]
  calc
    (4:ℚ) ≤ (rho*5)^2 := h3
    _ = (rho*5)^2*1 := by ring
    _ ≤ (rho*5)^2*(rho*5)^t := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

set_option maxHeartbeats 3000000 in
theorem B_rank {n p : ℕ} (hp : p∈n.primeFactors) (hd : 2 ≤ n.primeFactors.card) :
    (B p (R n p):ℚ) ≤ W n.primeFactors.card (rank n.primeFactors p)*(R n p:ℚ) := by
  let d := n.primeFactors.card
  let i := rank n.primeFactors p
  let r := R n p
  change (B p r:ℚ) ≤ W d i*(r:ℚ)
  have hi : i < d := rank_lt hp
  have hρ := rho_pos
  have hρi := rho_pow_nonneg i
  have hd' : 2 ≤ d := hd
  have hprime := Nat.prime_of_mem_primeFactors hp
  have h2 := hprime.two_le
  have hpos : 0 < r := R_pos n p
  have hnonneg : 0 ≤ (r:ℚ) := by positivity
  have hbelow : i+1 < d → ∃ q∈n.primeFactors, q < p := rank_has_smaller hp
  by_cases hp2 : p=2
  · subst p
    have hlast : i+1=d := rank_two hp
    have hino : i≠0 := by omega
    have hr : 3^i ≤ r := R_lower (n := n) (p := 2) (base := 3) (by
      intro q hq
      have := (above_mem.mp hq).2
      omega)
    have hrq : (3:ℚ)^i ≤ (r:ℚ) := by exact_mod_cast hr
    have hB : (B 2 r:ℚ) ≤ 1 := by exact_mod_cast B_two_le r
    have hg : (1:ℚ) ≤ (rho*3)^i := one_le_power _ (by norm_num [rho]) i
    rw [mul_pow] at hg
    rw [W,if_neg hino,if_pos hlast]
    calc
      (B 2 r:ℚ) ≤ 1 := hB
      _ ≤ rho^i*(3:ℚ)^i := hg
      _ ≤ rho^i*(r:ℚ) := mul_le_mul_of_nonneg_left hrq hρi
  by_cases hp3 : p=3
  · subst p
    have hbase : ∀ q∈Above n.primeFactors 3, 5 ≤ q := fun _ hq => above_three_ge hq
    have hr : 5^i ≤ r := R_lower hbase
    have hrq : (5:ℚ)^i ≤ (r:ℚ) := by exact_mod_cast hr
    have hB : (B 3 r:ℚ) ≤ 4 := by exact_mod_cast B_three_le r
    by_cases hi0 : i=0
    · have him0 : i+1 < d := by omega
      have hsmall := hbelow him0
      have h2mem : 2∈n.primeFactors := by
        obtain ⟨q,hq,hq3⟩ := hsmall
        have := (Nat.prime_of_mem_primeFactors hq).two_le
        have he : q=2 := by omega
        simpa [he] using hq
      have hR : 2 ≤ r := by
        have hh : 2*5^i ≤ r := R_lower_mid hbase hsmall
        simpa [hi0] using hh
      have hcount := B_three_even hR (R_even h2mem)
      have hcountq : (2:ℚ)*(B 3 r:ℚ) ≤ (r:ℚ) := by exact_mod_cast hcount
      rw [W,if_pos hi0]
      linarith
    · by_cases hlast : i+1=d
      · rw [W,if_neg hi0,if_pos hlast]
        by_cases hi1 : i=1
        · have hR : 5 ≤ r := by simpa [hi1] using hr
          have hh := B_three_last_one hR
          have hhq : (5:ℚ)*(B 3 r:ℚ) ≤ 2*(r:ℚ) := by exact_mod_cast hh
          rw [hi1,pow_one]
          unfold rho
          linarith
        · have hg := pow5_growth i (two_le_of_ne_zero_one hi0 hi1)
          calc
            (B 3 r:ℚ) ≤ 4 := hB
            _ ≤ rho^i*(5:ℚ)^i := hg
            _ ≤ rho^i*(r:ℚ) := mul_le_mul_of_nonneg_left hrq hρi
      · have him : i+1 < d := by omega
        have hmid : 2*5^i ≤ r := R_lower_mid hbase (hbelow him)
        by_cases hi1 : i=1
        · have hpart := rank_partition hp
          have hb := below_three (n := n)
          have hd3 : d=3 := by change i+(Below n.primeFactors 3).card+1=d at hpart; omega
          have hR : 10 ≤ r := by simpa [hi1] using hmid
          have hcount := B_three_mid_one hR
          have hcountq : (10:ℚ)*(B 3 r:ℚ) ≤ 3*(r:ℚ) := by exact_mod_cast hcount
          rw [W,if_neg hi0,if_neg hlast,if_pos ⟨hd3,hi1⟩]
          linarith
        · have hg := pow5_growth i (two_le_of_ne_zero_one hi0 hi1)
          have hm : (2:ℚ)*(5:ℚ)^i ≤ (r:ℚ) := by exact_mod_cast hmid
          have hmul := mul_le_mul_of_nonneg_left hm hρi
          have hbound : (B 3 r:ℚ) ≤ (2/3:ℚ)*rho^i*(r:ℚ) := by
            have haux : (B 3 r:ℚ) ≤ rho^i*(5:ℚ)^i := le_trans hB hg
            have haux' : (2:ℚ)*(B 3 r:ℚ) ≤ rho^i*(r:ℚ) := by
              calc
                (2:ℚ)*(B 3 r:ℚ) ≤ 2*(rho^i*(5:ℚ)^i) :=
                  mul_le_mul_of_nonneg_left haux (by norm_num)
                _ = rho^i*(2*(5:ℚ)^i) := by ring
                _ ≤ rho^i*(r:ℚ) := hmul
            have hnon : 0 ≤ (B 3 r:ℚ) := by positivity
            linarith
          exact le_trans hbound (mul_le_mul_of_nonneg_right (W_mid (d := d) (i := i) (Nat.pos_of_ne_zero hi0) him) hnonneg)
  have h5 : 5 ≤ p := by
    by_contra! h
    have he : p=4 := by omega
    subst p
    exact (by decide : ¬ Nat.Prime 4) hprime
  have hbase : ∀ q∈Above n.primeFactors p, p ≤ q := fun _ hq => le_of_lt (above_mem.mp hq).2
  have hr : p^i ≤ r := R_lower hbase
  by_cases hi0 : i=0
  · have him0 : i+1 < d := by omega
    have hm : 2*p^i ≤ r := R_lower_mid hbase (hbelow him0)
    have hR : 2 ≤ r := by simpa [hi0] using hm
    have hh := B_half hprime h5 hR
    have hhq : (2:ℚ)*(B p r:ℚ) ≤ (r:ℚ) := by exact_mod_cast hh
    rw [W,if_pos hi0]
    linarith
  · by_cases hlast : i+1=d
    · rw [W,if_neg hi0,if_pos hlast]
      exact B_density hprime h5 i r hr
    · have him : i+1 < d := by omega
      have hm : 2*p^i ≤ r := R_lower_mid hbase (hbelow him)
      have hb := B_density_mid hprime h5 i r hm
      exact le_trans hb (mul_le_mul_of_nonneg_right (W_mid (d := d) (i := i) (Nat.pos_of_ne_zero hi0) him) hnonneg)

def BadAt (n p : ℕ) : Finset ℕ := (range n).filter (fun m => Bad p (m/P n p))
theorem mem_bad_at {n p m : ℕ} : m∈BadAt n p ↔ m < n ∧ Bad p (m/P n p) := by simp [BadAt]
theorem bad_at_count {n p : ℕ} (hn : n≠0) (hp : p∈n.primeFactors) :
    (BadAt n p).card ≤ P n p * B p (R n p) := by
  let f := fun t : ℕ => (range (P n p)).image (fun j => P n p*t+j)
  have hP := P_pos hp
  have hsplit := factor_split hn hp
  have hs : BadAt n p ⊆ (S p (R n p)).biUnion f := by
    intro m hm
    obtain ⟨hlt,hbad⟩ := mem_bad_at.mp hm
    have hlt' : m/P n p < R n p := by
      apply (Nat.div_lt_iff_lt_mul hP).mpr
      rwa [Nat.mul_comm,← hsplit]
    have hrem : m%P n p < P n p := Nat.mod_lt _ hP
    have he := Nat.div_add_mod m (P n p)
    apply mem_biUnion.mpr
    exact ⟨m/P n p,memS.mpr ⟨hlt',hbad⟩,mem_image.mpr ⟨m%P n p,mem_range.mpr hrem,he⟩⟩
  calc
    (BadAt n p).card ≤ ((S p (R n p)).biUnion f).card := card_le_card hs
    _ ≤ ∑ t ∈ S p (R n p), (f t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ S p (R n p), P n p := by
      apply sum_le_sum
      intro t ht
      exact le_trans card_image_le (by rw [card_range])
    _ = P n p*B p (R n p) := by simp [B,Nat.mul_comm]

theorem bad_at_weight {n p : ℕ} (hn : n≠0) (hp : p∈n.primeFactors) (hd : 2 ≤ n.primeFactors.card) :
    ((BadAt n p).card:ℚ) ≤ W n.primeFactors.card (rank n.primeFactors p)*(n:ℚ) := by
  have hsplit : (n:ℚ)=(P n p:ℚ)*(R n p:ℚ) := by exact_mod_cast factor_split hn hp
  have hc := bad_at_count hn hp
  have hB := B_rank hp hd
  calc
    ((BadAt n p).card:ℚ) ≤ (P n p:ℚ)*(B p (R n p):ℚ) := by exact_mod_cast hc
    _ ≤ (P n p:ℚ)*(W n.primeFactors.card (rank n.primeFactors p)*(R n p:ℚ)) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ = W n.primeFactors.card (rank n.primeFactors p)*((P n p:ℚ)*(R n p:ℚ)) := by ring
    _ = W n.primeFactors.card (rank n.primeFactors p)*(n:ℚ) := by rw [← hsplit]

theorem dvd_from_powers {n v : ℕ} (hn : n≠0) (hv : v≠0)
    (h : ∀ p∈n.primeFactors, P n p∣v) : n∣v := by
  apply (Nat.factorization_prime_le_iff_dvd hn hv).mp
  intro p hp
  by_cases hmem : p∈n.primeFactors
  · exact (hp.pow_dvd_iff_le_factorization hv).mp (h p hmem)
  · have he : n.factorization p=0 := by
      by_contra hne
      apply hmem
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr hne
    simp [he]


end HarmonicCover136

namespace HarmonicCover136
open Finset
theorem strong_lt (n : ℕ) (hn : 0 < n) (hd : 2 ≤ n.primeFactors.card) : ∃ m : ℕ, 0 < m ∧ m < n ∧ n ∣ (harmonic m).den := by
  have hn0 : n ≠ 0 := by omega
  let U := n.primeFactors.biUnion (BadAt n)
  have hcard : U.card < n := by
    have hsumN : U.card ≤ ∑ p ∈ n.primeFactors, (BadAt n p).card := card_biUnion_le
    have hsum : (U.card:ℚ) ≤ ∑ p ∈ n.primeFactors, ((BadAt n p).card:ℚ) := by
      have hc : (U.card : ℚ) ≤ ((∑ p ∈ n.primeFactors, (BadAt n p).card : ℕ) : ℚ) := by
        exact_mod_cast hsumN
      simpa only [Nat.cast_sum] using hc
    have hnq : 0 < (n:ℚ) := by exact_mod_cast hn
    have hlt : (U.card:ℚ) < (n:ℚ) := calc
      (U.card:ℚ) ≤ ∑ p ∈ n.primeFactors, ((BadAt n p).card:ℚ) := hsum
      _ ≤ ∑ p ∈ n.primeFactors, W n.primeFactors.card (rank n.primeFactors p)*(n:ℚ) := by
        apply sum_le_sum
        intro p hp
        exact bad_at_weight hn0 hp hd
      _ = (∑ p ∈ n.primeFactors, W n.primeFactors.card (rank n.primeFactors p))*(n:ℚ) := by rw [sum_mul]
      _ = (∑ i ∈ range n.primeFactors.card, W n.primeFactors.card i)*(n:ℚ) := by rw [rank_sum]
      _ < (n:ℚ) := by simpa only [one_mul] using mul_lt_mul_of_pos_right (sum_W _ hd) hnq
    exact_mod_cast hlt
  have hm : ∃ m∈range n, m∉U := by
    by_contra h
    have hsub : range n ⊆ U := by
      intro m hm
      by_contra hnot
      exact h ⟨m,hm,hnot⟩
    have hc := card_le_card hsub
    rw [card_range] at hc
    exact (not_le_of_gt hcard) hc
  obtain ⟨m,hml,hmU⟩ := hm
  have hlt := mem_range.mp hml
  have hm0 : 0 < m := by
    by_contra! he
    have hmz : m=0 := by omega
    subst m
    have hcardpos : 0 < n.primeFactors.card := lt_of_lt_of_le (by decide : 0 < 2) hd
    obtain ⟨p,hp⟩ := card_pos.mp hcardpos
    apply hmU
    exact mem_biUnion.mpr ⟨p,hp,mem_bad_at.mpr ⟨hn,by simpa using bad_zero p⟩⟩
  refine ⟨m,hm0,hlt,?_⟩
  apply dvd_from_powers hn0 (harmonic m).den_nz
  intro p hp
  by_contra hmiss
  have he : 0 < n.factorization p := by
    have hs : p ∈ n.factorization.support := by simpa only [Nat.support_factorization] using hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
  have hbad : Bad p (m/P n p) :=
    (quotient_bad_iff (Nat.prime_of_mem_primeFactors hp) he).mpr hmiss
  exact hmU (mem_biUnion.mpr ⟨p,hp,mem_bad_at.mpr ⟨hlt,hbad⟩⟩)
end HarmonicCover136

namespace HarmonicCover136
open Finset

lemma bad_pair (p i : ℕ) (hp : p.Prime) (hi : 1 ≤ i) (hip : i < p) :
    BadRat p (((i : ℚ)⁻¹) + (((p-i : ℕ) : ℚ)⁻¹)) := by
  have hsub : 0 < p-i := by omega
  have hni : ¬p ∣ i := Nat.not_dvd_of_pos_of_lt (by omega) hip
  have hns : ¬p ∣ p-i := Nat.not_dvd_of_pos_of_lt hsub (by omega)
  apply bad_fraction hp (a := (p : ℤ)) (b := i*(p-i))
  · intro h; exact (hp.dvd_mul.mp h).elim hni hns
  · simp
  · have hiq : (i : ℚ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
    have hsq : ((p-i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show p-i ≠ 0 by omega)
    have hsum : (i : ℚ) + ((p-i : ℕ) : ℚ) = p := by exact_mod_cast (Nat.add_sub_of_le (by omega : i ≤ p))
    push_cast
    field_simp
    linarith

lemma bad_sum {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ i ∈ s, BadRat p (f i)) : BadRat p (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [BadRat]
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact bad_add hp (hf a (mem_insert_self _ _)) (ih (fun i hi => hf i (mem_insert_of_mem hi)))

lemma sum_inverse_reflect (p : ℕ) (hp : 0 < p) :
    (∑ i ∈ Icc 1 (p-1), ((p-i : ℕ) : ℚ)⁻¹) =
      ∑ i ∈ Icc 1 (p-1), (i : ℚ)⁻¹ := by
  apply Finset.sum_bij (fun i _ => p-i)
  · intro i hi; simp only [mem_Icc] at hi ⊢; omega
  · intro i hi j hj h; simp only [mem_Icc] at hi hj; omega
  · intro j hj; refine ⟨p-j, ?_, ?_⟩ <;> simp only [mem_Icc] at * <;> omega
  · intro i hi; rfl

lemma harmonic_prime_num (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (p : ℤ) ∣ (harmonic (p-1)).num := by
  have hpgt : 2 < p := by have := hp.two_le; omega
  have hs : BadRat p (∑ i ∈ Icc 1 (p-1), ((i : ℚ)⁻¹ + (((p-i : ℕ) : ℚ)⁻¹))) := by
    apply bad_sum hp
    intro i hi
    have hi' := mem_Icc.mp hi
    exact bad_pair p i hp hi'.1 (by omega)
  have hsum : harmonic (p-1) = ∑ i ∈ Icc 1 (p-1), (i : ℚ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]
  rw [sum_add_distrib, sum_inverse_reflect p (by omega), ← hsum] at hs
  have hh : BadRat p (2 * harmonic (p-1)) := by simpa [two_mul] using hs
  have hnum : p ∣ ((2 : ℤ) * (harmonic (p-1)).num).natAbs := by
    apply bad_fraction_num hp (b := (harmonic (p-1)).den) (Rat.den_nz _ ) hh
    push_cast
    rw [mul_div_assoc, Rat.num_div_den]
  have hnum' : (p : ℤ) ∣ (2 : ℤ) * (harmonic (p-1)).num := intdvd.mpr hnum
  have hp2' : ¬ p ∣ 2 := by intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have : p ∣ 2 * (harmonic (p-1)).num.natAbs := by norm_num [Int.natAbs_mul] at hnum ⊢; exact hnum
  exact intdvd.mpr ((hp.dvd_mul.mp this).resolve_left hp2')
end HarmonicCover136

open OMA.S_oeis_a113570 HarmonicCover136

theorem OMA.solution : type_of% @OMA.S_oeis_a113570.main := by
  intro k hk hf
  by_cases h1 : k = 1
  · exact Or.inl h1
  by_cases h2 : k = 2
  · exact Or.inr (Or.inl h2)
  have hk2 : 2 ≤ k := by omega
  have hpow : IsPrimePow k := by
    by_contra hn
    have hd : 2 ≤ k.primeFactors.card := Finset.one_lt_card.mpr ((Nat.not_isPrimePow_iff_nontrivial_of_two_le hk2).mp hn)
    obtain ⟨m,hm,hlt,hdiv⟩ := strong_lt k (by omega) hd
    have hmem : m ∈ {j : ℕ | 1 ≤ j ∧ ((k : ℤ) ∣ (harmonic j).num ∨ k ∣ (harmonic j).den)} :=
      ⟨hm, Or.inr hdiv⟩
    have hle : f k ≤ m := Nat.sInf_le hmem
    omega
  obtain ⟨p,e,hp,he,hpk⟩ := ((isPrimePow_nat_iff k).mp hpow)
  have hkp : k = p ^ e := hpk.symm
  by_cases he1 : e = 1
  · subst e
    simp only [pow_one] at hkp
    have hp2 : p ≠ 2 := by intro hh; apply h2; omega
    have hpgt : 2 < p := by have := hp.two_le; omega
    have hmem : p-1 ∈ {j : ℕ | 1 ≤ j ∧ ((p : ℤ) ∣ (harmonic j).num ∨ p ∣ (harmonic j).den)} :=
      ⟨by omega, Or.inl (harmonic_prime_num p hp hp2)⟩
    have hle : f p ≤ p-1 := Nat.sInf_le hmem
    rw [hkp] at hf
    omega
  · exact Or.inr (Or.inr ⟨p,e,hp,by omega,hkp⟩)
