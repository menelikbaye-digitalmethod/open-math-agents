import OMAReductions.R_mo_337981_R1
import Mathlib

/-!
# Finite candidate intervals for the divisor-variance conjecture

For a collision with smaller input m and larger input n, the endpoint
variance inequalities give 2n < m τ(n). Bounding the cube of the divisor
count prime by prime gives 35n² < 192m³. When n is coprime to 210 the
sharper bound is 8n² < m³. The constant in the global divisor-count bound
is attained at 2520. Both intervals admit a divisibility sieve in
terms of the reduced denominator for m. The finite prefix verified below
handles every smaller input through 16 against unrestricted partners.

Credit to @SaveEnergy. The moment identity, endpoint estimates and
the argument for 2n < m τ(n) are adapted from @thehalvo's root desk notes.
The parent reduction is by @rickyrobinett.
-/

namespace OMA.R_mo_337981_R1_H2_R1

open Finset OMA.S_mo_337981

private def factor (p : ℕ) (u : ℚ) (n : ℕ) := if p ∣ n then u else 1

private def weight (n : ℕ) : ℚ :=
  factor 2 8 n * factor 3 3 n * factor 5 (8/5) n * factor 7 (8/7) n

private lemma factor_mul {p a b : ℕ} (u : ℚ) (hp : p.Prime) (hc : a.Coprime b) :
    factor p u (a*b) = factor p u a * factor p u b := by
  have hn : ¬ (p ∣ a ∧ p ∣ b) := by
    rintro ⟨ha,hb⟩
    have := Nat.dvd_gcd ha hb
    rw [hc.gcd_eq_one] at this
    exact hp.not_dvd_one this
  by_cases ha : p ∣ a <;> by_cases hb : p ∣ b <;> simp_all [factor, hp.dvd_mul]

private lemma weight_mul {a b : ℕ} (hc : a.Coprime b) :
    weight (a*b) = weight a * weight b := by
  unfold weight
  rw [factor_mul 8 (by decide) hc, factor_mul 3 (by decide) hc,
    factor_mul (8/5) (by decide) hc, factor_mul (8/7) (by decide) hc]
  ring

private lemma weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight factor
  positivity

private lemma local_bound {p : ℕ} (hp : 2 ≤ p) {C : ℚ} (hC : 0 ≤ C)
    (base : ∀ i ≤ 3, ((i:ℕ)+1 : ℚ)^3 ≤ C * (p:ℚ)^i) (e : ℕ) :
    ((e:ℚ)+1)^3 ≤ C * (p:ℚ)^e := by
  induction e with
  | zero => exact base 0 (by decide)
  | succ e ih =>
    by_cases h : e < 3
    · exact base (e+1) (by omega)
    have h3 : 3 ≤ (e:ℚ) := by exact_mod_cast (show 3 ≤ e by omega)
    have h₁ : ((e:ℚ)+2)^3 ≤ 2*((e:ℚ)+1)^3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h3) (sq_nonneg ((e:ℚ)+2)),
        sq_nonneg ((e:ℚ)-3), mul_nonneg (sub_nonneg.mpr h3) (show (0:ℚ) ≤ e by positivity)]
    have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
    rw [Nat.cast_succ, pow_succ (p:ℚ)]
    nlinarith only [h₁, mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℚ) ≤ 2),
      mul_le_mul_of_nonneg_right hp' (mul_nonneg hC (pow_nonneg (Nat.cast_nonneg p) e))]

private lemma factor_pow {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (u : ℚ) (e : ℕ) :
    factor r u (p^(e+1)) = if r = p then u else 1 := by
  have h : r ∣ p^(e+1) ↔ r = p := by
    constructor
    · intro hd
      exact (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd)
    · rintro rfl
      exact dvd_pow_self _ (by omega)
  simp [factor,h]

private lemma prime_bound {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (((p^e).divisors.card : ℕ) : ℚ)^3 ≤ weight (p^e) * (p:ℚ)^e := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range, Nat.cast_add, Nat.cast_one]
  cases e with
  | zero => norm_num [weight, factor]
  | succ e =>
    unfold weight
    rw [factor_pow (by decide) hp, factor_pow (by decide) hp,
      factor_pow (by decide) hp, factor_pow (by decide) hp]
    by_cases hb : p < 8
    · interval_cases p <;> first | (exfalso; exact (by decide : ¬Nat.Prime _) hp) | (apply local_bound (by decide) (by norm_num); intro i hi; interval_cases i <;> norm_num)
    · have hp8 : (8:ℚ) ≤ p := by exact_mod_cast (show 8 ≤ p by omega)
      simp only [if_neg (show 2 ≠ p by omega), if_neg (show 3 ≠ p by omega),
        if_neg (show 5 ≠ p by omega), if_neg (show 7 ≠ p by omega), one_mul]
      have h := local_bound (p:=8) (C:=1) (by decide) (by decide)
        (by intro i hi; interval_cases i <;> norm_num) (e+1)
      exact (by simpa only [one_mul, Nat.cast_ofNat] using h : ((↑(e+1) : ℚ)+1)^3 ≤ (8:ℚ)^(e+1)).trans (pow_le_pow_left₀ (by norm_num) hp8 _)

theorem divisor_cube (n : ℕ) : (n.divisors.card : ℚ)^3 ≤ weight n * n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p e hp => simpa only [Nat.cast_pow] using prime_bound hp e
  | coprime a b _ _ hc ha hb =>
    rw [hc.card_divisors_mul, Nat.cast_mul, mul_pow, weight_mul hc, Nat.cast_mul]
    calc
      _ ≤ (weight a * a) * (weight b * b) := mul_le_mul ha hb (by positivity)
        (mul_nonneg (weight_pos a).le (Nat.cast_nonneg _))
      _ = _ := by ring

theorem cube_global (n : ℕ) : 35*n.divisors.card^3 ≤ 1536*n := by
  have h := divisor_cube n
  have f (p : ℕ) (u : ℚ) (hu : 1 ≤ u) : factor p u n ≤ u := by
    unfold factor
    split <;> first | exact le_rfl | exact hu
  have hf (p : ℕ) (u : ℚ) (hu : 0 ≤ u) : 0 ≤ factor p u n := by
    unfold factor
    split <;> positivity
  have hw : weight n ≤ 8*3*(8/5)*(8/7) := by
    unfold weight
    gcongr <;> first | apply f; norm_num | positivity | apply hf; norm_num
  have h' := h.trans (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg n))
  exact_mod_cast (show (35:ℚ)*(n.divisors.card : ℚ)^3 ≤ 1536*n by linarith)

theorem cube_rough {n : ℕ} (hn : n.Coprime 210) : n.divisors.card^3 ≤ n := by
  have hn' {p : ℕ} (hp : p.Prime) (hdiv : p ∣ 210) : ¬p ∣ n := by
    intro hd
    have h := Nat.dvd_gcd hd hdiv
    rw [hn.gcd_eq_one] at h
    exact hp.not_dvd_one h
  have h := divisor_cube n
  simp only [weight,factor, if_neg (hn' (p:=2) (by decide) (by decide)),
    if_neg (hn' (p:=3) (by decide) (by decide)), if_neg (hn' (p:=5) (by decide) (by decide)),
    if_neg (hn' (p:=7) (by decide) (by decide)), one_mul] at h
  exact_mod_cast h

private def spread (n : ℕ) : ℤ :=
  (n.divisors.card : ℤ) * (∑ d ∈ n.divisors, (d:ℤ)^2) - (∑ d ∈ n.divisors, (d:ℤ))^2
private def mass (n : ℕ) := n*n.divisors.card^2
private def score (n : ℕ) : ℚ := Rat.divInt (spread n) (mass n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma finite_prefix : ((Finset.Icc 2 150).image score).card = (Finset.Icc 2 150).card := by
  decide +kernel

private theorem count_pos {n : ℕ} (hn : 0 < n) : 0 < n.divisors.card :=
  Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩

theorem endpoint_bound {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℚ) - 1)^2 ≤ 2 * n.divisors.card * divisorVariance n := by
  let μ : ℚ := (∑ d ∈ n.divisors, (d : ℚ)) / n.divisors.card
  have hne : n ≠ 1 := by omega
  have hpair : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors, show n ≠ 0 by omega]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => ((d : ℚ) - μ)^2)
    hpair (fun i _ _ => sq_nonneg _)
  rw [Finset.sum_insert (by simpa using Ne.symm hne), Finset.sum_singleton, Nat.cast_one] at h
  have hc : (n.divisors.card : ℚ) ≠ 0 := by exact_mod_cast (count_pos (by omega : 0 < n)).ne'
  change _ ≤ 2 * (n.divisors.card : ℚ) * ((∑ d ∈ n.divisors, ((d : ℚ) - μ)^2) / n.divisors.card)
  rw [mul_assoc, mul_div_cancel₀ _ hc]
  nlinarith [sq_nonneg ((n : ℚ) + 1 - 2 * μ)]

theorem moment {n : ℕ} (hn : 0 < n) :
    (n.divisors.card : ℚ)^2 * divisorVariance n =
      n.divisors.card * (↑(∑ d ∈ n.divisors, d^2) : ℚ) - (↑(∑ d ∈ n.divisors, d) : ℚ)^2 := by
  let μ : ℚ := (∑ d ∈ n.divisors, (d : ℚ)) / n.divisors.card
  let D := n.divisors
  have hc : (D.card : ℚ) ≠ 0 := by exact_mod_cast (count_pos hn).ne'
  change (D.card : ℚ)^2 * ((∑ d ∈ D, ((d : ℚ) - μ)^2) / D.card) = _
  have hex (x : ℚ) : (x - μ)^2 = x^2 - x*(2*μ) + μ^2 := by ring
  simp_rw [hex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp only [Finset.sum_const, nsmul_eq_mul]
  push_cast
  dsimp only [μ]
  change _ = (D.card : ℚ) * (∑ d ∈ D, (d : ℚ)^2) - (∑ d ∈ D, (d : ℚ))^2
  dsimp only [D] at *
  field_simp
  ring

theorem variance_upper {m : ℕ} (hm : 2 ≤ m) :
    4 * divisorVariance m ≤ ((m : ℚ)-1)^2 := by
  let t : ℚ := m.divisors.card
  let b : ℚ := ∑ d ∈ m.divisors, (d:ℚ)^2
  let s : ℚ := ∑ d ∈ m.divisors, (d:ℚ)
  have hsum := Finset.sum_le_sum (s := m.divisors) (f := fun d : ℕ => (d:ℚ)^2 + m)
    (g := fun d : ℕ => ((m:ℚ)+1)*d) (by
      intro d hd
      have hd1 : 1 ≤ (d:ℚ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
      have hdm : (d:ℚ) ≤ m := by exact_mod_cast Nat.le_of_dvd (by omega : 0 < m) (Nat.dvd_of_mem_divisors hd)
      nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hdm)])
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  change b + t*m ≤ ((m:ℚ)+1)*s at hsum
  have he := moment (by omega : 0 < m)
  push_cast at he
  change t^2*divisorVariance m = t*b - s^2 at he
  have ht : 0 < t := by dsimp [t]; exact_mod_cast count_pos (by omega : 0 < m)
  apply le_of_mul_le_mul_left (a := t^2) _ (sq_pos_of_pos ht)
  nlinarith only [he, mul_le_mul_of_nonneg_left hsum ht.le,
    sq_nonneg (t*((m:ℚ)+1)-2*s)]

private theorem collision_size {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (hc : (m:ℚ)*divisorVariance n = (n:ℚ)*divisorVariance m) :
    2*n < m*n.divisors.card := by
  have hup := variance_upper hm
  have hlo := endpoint_bound (by omega : 2 ≤ n)
  let t : ℚ := n.divisors.card
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have hmn' : (m:ℚ) < n := by exact_mod_cast hmn
  have hm' : (2:ℚ) ≤ m := by exact_mod_cast hm
  have h : 2*(m:ℚ)*((n:ℚ)-1)^2 ≤ t*n*((m:ℚ)-1)^2 := calc
    _ ≤ 2*(m:ℚ)*(2*t*divisorVariance n) :=
      mul_le_mul_of_nonneg_left hlo (by positivity)
    _ = t*n*(4*divisorVariance m) := by linear_combination 4*t*hc
    _ ≤ _ := mul_le_mul_of_nonneg_left hup (mul_nonneg ht (Nat.cast_nonneg _))
  have hl : 2*n < m*n.divisors.card := by
    by_contra! hx
    have hx' : (m:ℚ)*t ≤ 2*n := by dsimp [t]; exact_mod_cast hx
    have hs : ((m:ℚ)*((n:ℚ)-1))^2 ≤ ((n:ℚ)*((m:ℚ)-1))^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (m:ℚ)),
        mul_le_mul_of_nonneg_right hx' (by positivity : 0 ≤ (n:ℚ)*((m:ℚ)-1)^2)]
    have hp := (sq_le_sq₀ (mul_nonneg (Nat.cast_nonneg _) (by linarith : 0 ≤ (n:ℚ)-1))
      (mul_nonneg (Nat.cast_nonneg _) (by linarith : 0 ≤ (m:ℚ)-1))).1 hs
    linarith
  exact hl

private lemma mass_pos {n : ℕ} (hn : 0 < n) : 0 < mass n := by
  unfold mass
  exact Nat.mul_pos hn (pow_pos (count_pos hn) _)

private lemma score_variance {n : ℕ} (hn : 0 < n) :
    score n = divisorVariance n / n := by
  have he := moment hn
  push_cast at he
  rw [score, Rat.divInt_eq_div, spread, mass]
  push_cast
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have ht : 0 < (n.divisors.card : ℚ) := by exact_mod_cast count_pos hn
  field_simp
  linear_combination -he

private lemma collision_profiles {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (he : score m = score n) :
    35*n^2 < 192*m^3 ∧ (n.Coprime 210 → 8*n^2 < m^3) := by
  have hmv : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hnv : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n by omega)
  rw [score_variance (by omega), score_variance (by omega),
    div_eq_div_iff hmv.ne' hnv.ne'] at he
  have h := collision_size hm hmn (by linear_combination -he)
  have hc := Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)
  rw [mul_pow, mul_pow] at hc
  constructor
  · have hb := Nat.mul_le_mul_left (m^3) (cube_global n)
    have h35 := Nat.mul_lt_mul_of_pos_left hc (by decide : 0 < 35)
    have hx : (35*n^2)*(8*n) < (192*m^3)*(8*n) := by nlinarith only [hb,h35]
    exact lt_of_mul_lt_mul_right' hx
  · intro hn
    have hb := Nat.mul_le_mul_left (m^3) (cube_rough hn)
    have hx : (8*n^2)*n < (m^3)*n := by nlinarith only [hb,hc]
    exact lt_of_mul_lt_mul_right' hx

private lemma collision_multiple {m n : ℕ} (hn : 0 < n) (he : score m = score n) :
    ∃ k : ℕ, mass n = (score m).den * k ∧ spread n = (score m).num * k := by
  have hd : (score n).den ∣ mass n := by exact_mod_cast Rat.den_dvd (spread n) (mass n)
  rw [← he] at hd
  obtain ⟨k,hk⟩ := hd
  refine ⟨k,hk,?_⟩
  have hdpos : 0 < ((score m).den : ℤ) := by exact_mod_cast (score m).den_pos
  have hg := (Rat.divInt_eq_divInt_iff (ne_of_gt hdpos)
    (show (mass n : ℤ) ≠ 0 by exact_mod_cast (mass_pos hn).ne')).mp
    ((Rat.num_divInt_den (score m)).trans he)
  rw [hk, Nat.cast_mul] at hg
  exact mul_right_cancel₀ hdpos.ne' (by linear_combination -hg)

private lemma small_isolated {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (hsmall : m ≤ 16) : score m ≠ score n := by
  intro he
  have hb := (collision_profiles hm hmn he).1
  have hm3 := Nat.pow_le_pow_left hsmall 3
  have hn : n ≤ 150 := by
    by_contra! h
    have h2 := Nat.pow_le_pow_left (show 151 ≤ n by omega) 2
    omega
  have hinj := Finset.card_image_iff.mp finite_prefix
  have heq := hinj (Finset.mem_Icc.mpr ⟨hm,by omega⟩)
    (Finset.mem_Icc.mpr ⟨by omega,hn⟩) he
  omega

/-- Candidates with no prime factor below 11 lie in the shorter search interval. -/
def H1 : Prop :=
  let S (x : ℕ) : ℤ := x.divisors.card * (∑ d ∈ x.divisors, (d:ℤ)^2) - (∑ d ∈ x.divisors, (d:ℤ))^2
  let M (x : ℕ) := x*x.divisors.card^2
  ∀ m n k : ℕ, 17 ≤ m → m < n → n.Coprime 210 → 8*n^2 < m^3 →
  M n = (Rat.divInt (S m) (M m)).den*k → S n ≠ (Rat.divInt (S m) (M m)).num*k

/-- Candidates divisible by 2, 3, 5 or 7 lie in the global divisor-count interval. -/
def H2 : Prop :=
  let S (x : ℕ) : ℤ := x.divisors.card * (∑ d ∈ x.divisors, (d:ℤ)^2) - (∑ d ∈ x.divisors, (d:ℤ))^2
  let M (x : ℕ) := x*x.divisors.card^2
  ∀ m n k : ℕ, 17 ≤ m → m < n → ¬n.Coprime 210 → 35*n^2 < 192*m^3 →
  M n = (Rat.divInt (S m) (M m)).den*k → S n ≠ (Rat.divInt (S m) (M m)).num*k

theorem main : H1 → H2 → OMA.R_mo_337981_R1.H2 := by
  intro h1 h2
  have ordered {m n : ℕ} (hm : 2 ≤ m) (hlt : m < n) (he : score m = score n) : False := by
    by_cases hsmall : m ≤ 16
    · exact small_isolated hm hlt hsmall he
    obtain ⟨k,hk,hs⟩ := collision_multiple (by omega : 0 < n) he
    obtain ⟨hb,hr⟩ := collision_profiles hm hlt he
    by_cases hrough : n.Coprime 210
    · exact h1 m n k (by omega) hlt hrough (hr hrough) hk hs
    · exact h2 m n k (by omega) hlt hrough hb hk hs
  intro m n hm hn he
  change (m:ℤ)*(m.divisors.card:ℤ)^2 * spread n =
    (n:ℤ)*(n.divisors.card:ℤ)^2 * spread m at he
  have h : score m = score n := by
    apply (Rat.divInt_eq_divInt_iff (show (mass m : ℤ) ≠ 0 by exact_mod_cast (mass_pos (by omega : 0 < m)).ne')
      (show (mass n : ℤ) ≠ 0 by exact_mod_cast (mass_pos (by omega : 0 < n)).ne')).mpr
    simp only [mass,Nat.cast_mul,Nat.cast_pow]
    linear_combination -he
  rcases lt_trichotomy m n with hlt | hmn | hgt
  · exact (ordered hm hlt h).elim
  · exact hmn
  · exact (ordered hn hgt h.symm).elim

end OMA.R_mo_337981_R1_H2_R1
