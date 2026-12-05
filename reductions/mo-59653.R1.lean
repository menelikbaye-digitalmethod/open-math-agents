import OMAStatements.S_mo_59653

/-!
# Multiplicity-one primes in the alternating binomial sum

Write `B n` for the central binomial coefficient. For a prime `p > 3` and
`d = 2p - 1 - N` in the specified interval, the normalized residue is
`(4/3)^d S(N)/p = (3^p-3)/p + 6 ∑_{j=1}^d (-4/3)^j / (j B j)` in the prime
field. At the endpoint, expanding `(1+X)^p` modulo the square of the prime
gives `S(2p-1) ≡ 3^p-3`. The recurrence and a reflection identity for the
central binomial coefficients give the other offsets.

For `N ≥ 200` and `1 ≤ h ≤ N`, at most `2h` interval primes can have their
squares dividing both `S N` and `S (N+h)`. Clearing denominators in the
recurrence gives a positive integer divisible by all these primes. Its size
bounds their number. With the prime-counting bound H1, this leaves at most
`1 + 15 log₂(2X)` exceptions in each sufficiently large interval `[X,2X]`.
The pointwise upper bound on vanishing residues in H2 remains open.

The original problem and computed examples are at https://mathoverflow.net/questions/59653.
The recurrence was recorded by perturbedmuffin in the Left to Solve team notes.
For the prime number theorem underlying H1, see the Prime Number Theorem +
project, https://alexkontorovich.github.io/PrimeNumberTheoremAnd/blueprint/corollaries-chapter.html.
-/

namespace OMA.R_mo_59653_R1

open PowerSeries Finset OMA.S_mo_59653

section Series

variable {R : Type*} [CommRing R]

private theorem series_coeff (n : ℕ) :
    coeff n (rescale (-1 : R) (PowerSeries.mk fun k : ℕ => (Nat.choose (n + k) n : R)) *
      (PowerSeries.mk fun k : ℕ => (2 : R) ^ k)) = (S n : R) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_rescale, coeff_mk, S, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    Int.cast_pow, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  apply sum_congr rfl
  intro k _
  rw [Nat.choose_symm_of_eq_add (show n + k = n + k by rfl)]
  ring

private theorem series_inverse (n : ℕ) :
    rescale (-1 : R) (PowerSeries.mk fun k : ℕ => (Nat.choose (n + k) n : R)) *
      (1 + X : PowerSeries R) ^ (n + 1) = 1 := by
  have he := congrArg (rescale (-1 : R)) (mk_add_choose_mul_one_sub_pow_eq_one R n)
  simpa only [map_mul, map_pow, map_sub, map_one, rescale_neg_one_X, sub_neg_eq_add] using he

private theorem geom_identity : (PowerSeries.mk (fun k : ℕ => (2 : R) ^ k)) * (1 - 2 * X) = 1 := by
  let G : PowerSeries R := PowerSeries.mk (fun k : ℕ => (2 : R) ^ k)
  rw [show G * (1 - 2 * X) = G - (G * X + G * X) by ring]
  dsimp only [G]
  ext n
  cases n with
  | zero => simp
  | succ n => simp [coeff_mk, pow_succ]; ring

private theorem geom_step (F : PowerSeries R) (n : ℕ) :
    coeff (n + 1) (F * (PowerSeries.mk fun k : ℕ => (2 : R) ^ k)) =
      2 * coeff n (F * (PowerSeries.mk fun k : ℕ => (2 : R) ^ k)) + coeff (n + 1) F := by
  let G : PowerSeries R := PowerSeries.mk (fun k : ℕ => (2 : R) ^ k)
  have e : F * G - (F * G * X + F * G * X) = F := by
    calc
      _ = F * (G * (1 - 2 * X)) := by ring
      _ = F := by rw [geom_identity, mul_one]
  have hc := congrArg (coeff (n + 1)) e
  simp only [map_sub, map_add, coeff_succ_mul_X] at hc
  linear_combination hc

private theorem weighted_full_row (m k : ℕ) :
    coeff (m + k) ((PowerSeries.mk (fun k : ℕ => (2 : R) ^ k)) * (1 + X)^m) = 2^k * 3^m := by
  induction m generalizing k with
  | zero => simp [coeff_mk]
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, mul_add, mul_one, map_add]
    rw [show m + 1 + k = (m + k) + 1 by omega, coeff_succ_mul_X]
    rw [show m + k + 1 = m + (k + 1) by omega, ih, ih, pow_succ, pow_succ]
    ring

private theorem weighted_preceding_row (m : ℕ) :
    2 * coeff m ((PowerSeries.mk (fun k : ℕ => (2 : R) ^ k)) * (1 + X)^(m + 1)) + 1 = 3^(m + 1) := by
  let G : PowerSeries R := PowerSeries.mk (fun k : ℕ => (2 : R) ^ k)
  let P : PowerSeries R := (1 + X) ^ (m + 1)
  have hP : coeff (m + 1) P = 1 := by
    change coeff (m + 1) ((1 + X : PowerSeries R)^(m + 1)) = 1
    have h := Polynomial.coeff_one_add_X_pow (R := R) (m + 1) (m + 1)
    rw [← Polynomial.coeff_coe] at h
    simpa only [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_X, Nat.choose_self, Nat.cast_one] using h
  have hc := geom_step P m
  rw [mul_comm P G, hP] at hc
  have hv : coeff (m + 1) (G * P) = 3^(m + 1) := by
    simpa [P] using (weighted_full_row (R := R) (m + 1) 0)
  exact hc.symm.trans hv

private theorem adjacent_series (n : ℕ) :
    rescale (-1 : R) (PowerSeries.mk fun k : ℕ => (Nat.choose (n + k) n : R)) =
      rescale (-1 : R) (PowerSeries.mk fun k : ℕ => (Nat.choose ((n + 1) + k) (n + 1) : R)) *
        (1 + X : PowerSeries R) := by
  let A (n : ℕ) := rescale (-1 : R) (PowerSeries.mk (fun k : ℕ => (Nat.choose (n + k) n : R)))
  let L : PowerSeries R := (1 + X)^(n + 1)
  have h : (A (n + 1) * (1 + X)) * L = 1 := by
    simpa [L, pow_succ (1 + X : PowerSeries R) (n + 1), mul_assoc, mul_left_comm, mul_comm]
      using series_inverse (R := R) (n + 1)
  calc
    A n = A n * ((A (n + 1) * (1 + X)) * L) := by rw [h, mul_one]
    _ = (A n * L) * (A (n + 1) * (1 + X)) := by ring
    _ = _ := by rw [show A n * L = 1 from series_inverse n, one_mul]

private theorem recurrence_cast (n : ℕ) :
    3 * (S (n + 1) : R) = 4 * (S n : R) + 2 * (-1)^(n + 1) * (Nat.centralBinom (n + 1) : R) := by
  let G : PowerSeries R := PowerSeries.mk (fun k : ℕ => (2 : R) ^ k)
  let A (n : ℕ) := rescale (-1 : R) (PowerSeries.mk (fun k : ℕ => (Nat.choose (n + k) n : R)))
  have cn (a b : ℕ) : coeff b (A a) = (-1:R)^b * (Nat.choose (a + b) a : R) := by
    rw [coeff_rescale, coeff_mk]
  have ca : (Nat.centralBinom (n + 1) : R) = 2 * Nat.choose (n + (n + 1)) n := by
    have cs := Nat.choose_symm_of_eq_add (show n + (n + 1) = n + (n + 1) by rfl)
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (n + 1) = (n + (n + 1)) + 1 by omega,
      Nat.choose_succ_succ', ← cs]
    push_cast
    ring
  have f := geom_step (A n) n
  have g := geom_step (A (n + 1)) n
  have h : A n * G = A (n + 1) * G + A (n + 1) * G * X := by
    have shift : A n = A (n + 1) * (1 + X) := adjacent_series n
    rw [shift]
    ring
  have c := congrArg (coeff (n + 1)) h
  simp only [map_add, coeff_succ_mul_X] at c
  rw [cn] at f g
  rw [show n + 1 + (n + 1) = 2 * (n + 1) by omega, ← Nat.centralBinom_eq_two_mul_choose] at g
  have diag (k : ℕ) : coeff k (A k * G) = (S k : R) := series_coeff k
  have hG : (PowerSeries.mk (fun k : ℕ => (2 : R)^k)) = G := rfl
  rw [hG] at f g
  simp only [diag] at c f g
  linear_combination 2 * c.symm + 2 * f + g - (-1)^(n + 1) * ca

/-- At the end of the two prime-length blocks the correction term is a Fermat quotient. -/
private theorem endpoint_ring {p : ℕ} (hp : p.Prime) (hz : (p:R)^2 = 0)
    (hf : ((2:R)^(p - 1) - 1) * (3 * 2^(p - 1) - 3^p) = 0) :
    (S (2 * p - 1) : R) = 3^p - 3 := by
  let G : PowerSeries R := PowerSeries.mk (fun k : ℕ => (2 : R) ^ k)
  let A (n : ℕ) := rescale (-1 : R) (PowerSeries.mk (fun k : ℕ => (Nat.choose (n + k) n : R)))
  have gcoeff (k : ℕ) : coeff k G = (2 : R)^k := coeff_mk ..
  let b : PowerSeries R := X^p
  let D : PowerSeries R := (1 + X)^p - 1 - b
  let V := 1 - 2 * b - 2 * D + 6 * b * D
  let K := -3 - 2 * b + (6 + 6 * b) * D
  have hp0 := hp.pos
  have hD : D^2 = 0 := by
    obtain ⟨w, hw⟩ := exists_add_pow_prime_eq hp (1 : PowerSeries R) X
    have hD' : D = (p:PowerSeries R) * (X * w) := by
      dsimp [D,b]
      rw [hw, one_pow]
      ring
    have z : (p : PowerSeries R)^2 = 0 := by
      simpa only [map_pow, map_natCast, map_zero] using congrArg (C (R := R)) hz
    rw [hD', mul_pow, z, zero_mul]
  have prod : ((1 + X)^(2 * p) : PowerSeries R) * V = 1 + b^2 * K := by
    rw [show 2 * p=p * 2 by omega, pow_mul, show (1 + X : PowerSeries R)^p=1 + b + D by
      dsimp [D]; ring]
    dsimp [V,K]
    linear_combination (1 - 2 * b - 2 * D + 6 * b * D + 2 * (1 + b) * (-2 + 6 * b)) * hD
  let n := 2 * p - 1
  have hi : A n * (1 + X : PowerSeries R)^(2 * p) = 1 := by
    simpa only [show n + 1=2 * p by dsimp [n]; omega] using (series_inverse (R := R) n)
  have herr : V * G = A n * G + ((A n * G) * K) * X^(2 * p) := by
    calc
      _ = (A n * (1 + X)^(2 * p)) * V * G := by rw [hi, one_mul]
      _ = (A n * G) * ((1 + X)^(2 * p) * V) := by ring
      _ = _ := by rw [prod]; dsimp [b]; rw [← pow_mul, Nat.mul_comm p 2]; ring
  have hc := congrArg (coeff n) herr
  have diag : coeff n (A n * G) = (S n : R) := series_coeff n
  simp only [map_add, diag, coeff_mul_X_pow', if_neg (show ¬ 2 * p ≤ n by dsimp [n]; omega),
    add_zero] at hc
  let m := p - 1
  have hpm : m + 1=p := by dsimp [m]; omega
  have hnm : n=m + p := by dsimp [m,n]; omega
  have hnmp : n=p + m := by omega
  have hl : coeff n (G * b) = (2:R)^m := by
    rw [hnm, coeff_mul_X_pow, gcoeff]
  have hdlo : 2 * coeff m (G * D) = 3^p - 2^p - 1 := by
    have hw := weighted_preceding_row (R := R) m
    rw [hpm] at hw
    simp only [D, mul_sub, mul_one, map_sub, gcoeff, b, coeff_mul_X_pow',
      if_neg (show ¬ p ≤ m by omega), sub_zero]
    rw [← hpm, pow_succ (2:R)]
    rw [← hpm] at hw
    linear_combination hw
  have hdhi : coeff n (G * D) = (2:R)^m * (3^p - 2^p - 1) := by
    simp only [D, mul_sub, mul_one, map_sub, gcoeff, hl]
    rw [hnmp, weighted_full_row, pow_add]
    ring
  have hs : V * G = G - (2:ℕ) • (G * b) - (2:ℕ) • (G * D) +
      (6:ℕ) • ((G * D) * X^p) := by
    dsimp [V,b]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hs] at hc
  simp only [map_add, map_sub, map_nsmul, gcoeff, hl, hdhi] at hc
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hc
  rw [hnm] at hc
  simp only [coeff_mul_X_pow, pow_add] at hc
  have hpow : (2:R)^p = 2^m * 2 := by rw [← hpm, pow_succ]
  rw [hpow] at hc hdlo
  change ((2:R)^m - 1) * (3 * 2^m - 3^p) = 0 at hf
  change (S n : R) = _
  rw [hnm]
  linear_combination -hc + 3 * hdlo + 2 * hf

end Series

theorem endpoint_congruence (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    (p : ℤ)^2 ∣ S (2 * p - 1) - (3^p - 3) := by
  have two : (2 : ZMod p) ≠ 0 := by
    exact fun eq => (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p)) ((ZMod.natCast_eq_zero_iff 2 p).mp eq)
  have ha := ZMod.pow_card_sub_one_eq_one two
  have hb := ZMod.pow_card (3 : ZMod p)
  have d1 : (p:ℤ) ∣ 2^(p - 1) - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ha, sub_self]
  have d2 : (p:ℤ) ∣ 3 * 2^(p - 1) - 3^p := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ha, hb]; ring
  have hmul : ((p^2 : ℕ) : ℤ) ∣ (2^(p - 1) - 1) * (3 * 2^(p - 1) - 3^p) := by
    simpa only [Nat.cast_pow, sq, Nat.cast_mul] using mul_dvd_mul d1 d2
  have hf := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^2)).mpr hmul
  push_cast at hf
  have hz : (p : ZMod (p^2))^2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hv := endpoint_ring (R := ZMod (p^2)) (Fact.out : p.Prime) hz hf
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hv, sub_self]

private theorem prime_dvd_reflected {p j : ℕ} [Fact p.Prime] (hj : 0 < j) (hlt : 2 * j < p) :
    p ∣ Nat.centralBinom (2 * p - j) := by
  let m := 2 * p - j
  have h1 : m%p = p - j := by
    rw [show m = p - j + p by dsimp [m]; omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h2 : (2 * m)%p = p - 2 * j := by
    rw [show 2 * m = p - 2 * j + 3 * p by dsimp [m]; omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2 * m) (k := m)
  rw [h1, h2, Nat.choose_eq_zero_of_lt (show p - 2 * j < p - j by omega), zero_mul, Nat.modEq_zero_iff_dvd] at h
  exact h

/-- Removing a prime factor from the reflected central binomial coefficient gives
the inverse of a small central binomial coefficient, up to the factor -12. -/
private theorem reflected_central {p : ℕ} [Fact p.Prime] (hp : 3 < p) (j : ℕ)
    (hj : 0 < j) (hlt : 2 * j < p) :
    (j : ZMod p) * (Nat.centralBinom j : ZMod p) *
      ((Nat.centralBinom (2 * p - j) / p : ℕ) : ZMod p) = -12 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst j
      let m := 2 * p - 1
      have hd := prime_dvd_reflected (p := p) (j := 1) (by decide) (by omega)
      let q := Nat.centralBinom m / p
      have hq : Nat.centralBinom m = p * q := (Nat.mul_div_cancel' hd).symm
      have h0 := Nat.succ_mul_centralBinom_succ m
      have h1 : (4 * p - 1) * q = Nat.centralBinom (2 * p) := by
        rw [show m + 1 = 2 * p by dsimp [m]; omega, show 2 * m + 1 = 4 * p - 1 by dsimp [m]; omega, hq] at h0
        have hp0 : 0 < 2 * p := by omega
        exact Nat.eq_of_mul_eq_mul_left hp0 (by linarith only [h0] : 2 * p * ((4 * p - 1) * q)=2 * p * _)
      have h2 := Choose.choose_mul_mul_modEq_choose_nat (p := p) (a := 4) (b := 2)
      have hb : (Nat.centralBinom (2 * p) : ZMod p) = 6 := by
        have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h2
        rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (2 * p)=p * 4 by omega,
          show 2 * p=p * 2 by omega]
        simpa only [show Nat.choose 4 2 = 6 by decide, Nat.cast_ofNat] using hc
      have h1' := congrArg (fun k : ℕ => (k : ZMod p)) h1
      simp only [Nat.cast_mul, Nat.cast_sub (show 1≤4 * p by omega), Nat.cast_ofNat,
        Nat.cast_one, ZMod.natCast_self, mul_zero, zero_sub, neg_one_mul, hb] at h1'
      simp only [Nat.zero_add, Nat.cast_one, one_mul, show Nat.centralBinom 1 = 2 by decide, Nat.cast_ofNat]
      change 2 * (q : ZMod p) = -12
      linear_combination -2 * h1'
    · have hj' : 0 < j := by omega
      let m := 2 * p - (j + 1)
      have hm : m + 1=2 * p - j := by dsimp [m]; omega
      have hd := prime_dvd_reflected (p := p) (j := j) hj' (by omega)
      have he := prime_dvd_reflected (p := p) (j := j + 1) (by omega) hlt
      let q := Nat.centralBinom m / p
      let q' := Nat.centralBinom (2 * p - j) / p
      have hq : Nat.centralBinom m = p * q := (Nat.mul_div_cancel' he).symm
      have hq' : Nat.centralBinom (m + 1) = p * q' := hm ▸ (Nat.mul_div_cancel' hd).symm
      have hrec := Nat.succ_mul_centralBinom_succ m
      rw [hq, hq'] at hrec
      have hred : (m + 1) * q'=2 * (2 * m + 1) * q := by
        apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p)
        simpa only [mul_assoc, mul_comm, mul_left_comm] using hrec
      have hlarge := congrArg (fun k : ℕ => (k : ZMod p)) hred
      have hsmall := congrArg (fun k : ℕ => (k : ZMod p)) (Nat.succ_mul_centralBinom_succ j)
      have hmcast : (m : ZMod p) = - (j : ZMod p) - 1 := by
        change ((2 * p - (j + 1) : ℕ) : ZMod p) = _
        rw [Nat.cast_sub (by omega)]
        push_cast
        simp
        ring
      push_cast at hlarge hsmall ⊢
      rw [hmcast] at hlarge
      have hprev := ih hj' (by omega)
      change (j: ZMod p) * (Nat.centralBinom j : ZMod p) * (q' : ZMod p) = -12 at hprev
      change ((j:ZMod p) + 1) * (Nat.centralBinom (j + 1) : ZMod p) * (q : ZMod p) = -12
      linear_combination (q : ZMod p) * hsmall + (Nat.centralBinom j : ZMod p) * hlarge + hprev

open Finset

private theorem small_nonzero {p a : ℕ} (ha : 0 < a) (hb : a < p) : (a : ZMod p) ≠ 0 :=
  fun h => Nat.not_dvd_of_pos_of_lt ha hb ((ZMod.natCast_eq_zero_iff a p).mp h)

private theorem four_nonzero {p : ℕ} [Fact p.Prime] (hp : 3 < p) : (4 : ZMod p) ≠ 0 := by
  have ht : (2 : ZMod p) ≠ 0 := small_nonzero (p := p) (a := 2) (by decide) (Nat.lt_trans (by decide : 2 < 3) hp)
  rw [show (4 : ZMod p) = 2 * 2 by ring]
  exact mul_ne_zero ht ht

/-- The residue after removing one prime factor, indexed by distance from `2p - 1`. -/
theorem residue_of_offset {p : ℕ} [Fact p.Prime] (hp : 3 < p) (d : ℕ) (hd : 2 * d < p) :
    ∃ t : ℤ, S (2 * p - 1 - d) = p * t ∧
      (4 * (3 : ZMod p)⁻¹)^d * (t : ZMod p) =
        ((((3 : ℤ)^p - 3) / (p : ℤ) : ℤ) : ZMod p) +
      6 * ∑ i ∈ Finset.range d, (-4 * (3 : ZMod p)⁻¹)^(i + 1) *
        (((i + 1 : ℕ) : ZMod p) * (Nat.centralBinom (i + 1) : ZMod p))⁻¹ := by
  have h3 : (3 : ZMod p) ≠ 0 := small_nonzero (by decide : 0 < 3) hp
  have h4 := four_nonzero hp
  induction d with
  | zero =>
    obtain ⟨y, hy⟩ := endpoint_congruence p hp
    have hdiv : (p : ℤ) ∣ 3^p - 3 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [ZMod.pow_card, sub_self]
    let Q : ℤ := (3^p - 3)/(p : ℤ)
    have he : (p:ℤ) * Q = 3^p - 3 := Int.mul_ediv_cancel' hdiv
    refine ⟨Q + p * y, ?_, ?_⟩
    · simp only [Nat.sub_zero]
      linear_combination hy - he
    · simp [Q]
  | succ d ih =>
    obtain ⟨t, ht, hr⟩ := ih (by omega)
    let m := 2 * p - (d + 1)
    let n := 2 * p - 1 - (d + 1)
    have hnm : n + 1=m := by dsimp [n,m]; omega
    have hm : 2 * p - 1 - d=m := by dsimp [m]; omega
    let b := Nat.centralBinom m / p
    have hbNat : Nat.centralBinom m = p * b :=
      (Nat.mul_div_cancel' (prime_dvd_reflected (j := d + 1) (by omega) hd)).symm
    have hrec := recurrence_cast (R := ℤ) n
    rw [hnm, ← hm, ht, hm, hbNat] at hrec
    push_cast at hrec
    have modRec := congrArg (fun x : ℤ => (x : ZMod p)) hrec
    push_cast at modRec
    simp only [ZMod.natCast_self, zero_mul, mul_zero, add_zero] at modRec
    have hu : (p : ℤ) ∣ S n :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((mul_eq_zero.mp modRec.symm).resolve_left h4)
    obtain ⟨u, hu⟩ := hu
    rw [hu] at hrec
    have pe : (p:ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have hrec' : 3 * t = 4 * u + 2 * (-1)^m * (b:ℤ) := by
      apply mul_left_cancel₀ pe
      linear_combination hrec
    have f := congrArg (fun x : ℤ => (x : ZMod p)) hrec'
    push_cast at f
    have sign : (-1 : ZMod p)^m = (-1)^(d + 1) := by
      rw [neg_one_pow_eq_pow_mod_two (R := ZMod p) m, neg_one_pow_eq_pow_mod_two (R := ZMod p) (d + 1)]
      congr 1
      dsimp [m]
      omega
    rw [sign] at f
    let W : ZMod p := ((d + 1 : ℕ) : ZMod p) * (Nat.centralBinom (d + 1) : ZMod p)
    have ref : W * (b : ZMod p) = -12 := reflected_central hp (d + 1) (by omega) hd
    have hw : W ≠ 0 := by
      intro he
      rw [he, zero_mul] at ref
      have h12 : (12 : ZMod p) ≠ 0 := by
        rw [show (12:ZMod p) = 3 * 4 by ring]
        exact mul_ne_zero h3 h4
      exact h12 (by linear_combination ref)
    have hb : (b : ZMod p) = -12 * W⁻¹ := by
      apply mul_left_cancel₀ hw
      calc
        W * (b : ZMod p) = -12 := ref
        _ = _ := by rw [mul_left_comm, mul_inv_cancel₀ hw, mul_one]
    let z := 4 * (3 : ZMod p)⁻¹
    have step : z * (u : ZMod p) = (t : ZMod p) + 6 * z * (-1)^(d + 1) * W⁻¹ := by
      have f' : 4 * (u : ZMod p) = 3 * (t : ZMod p) - 2 * (-1)^(d + 1) * (b : ZMod p) := by
        linear_combination -f
      calc
        _ = (3 : ZMod p)⁻¹ * (4 * (u : ZMod p)) := by dsimp [z]; ring
        _ = _ := by
          rw [f', hb]
          dsimp [z]
          linear_combination (t : ZMod p) * mul_inv_cancel₀ h3
    refine ⟨u, hu, ?_⟩
    change z^d * (t : ZMod p) = _ at hr
    change z^(d + 1) * (u : ZMod p) = _
    rw [pow_succ, mul_assoc, step, mul_add, hr]
    rw [Finset.sum_range_succ]
    have hpow : (-4 * (3 : ZMod p)⁻¹)^(d + 1) = (-1)^(d + 1) * (z^d * z) := by
      rw [show -4 * (3 : ZMod p)⁻¹ = (-1) * z by dsimp [z]; ring, mul_pow, pow_succ z]
    rw [hpow]
    dsimp only [W]
    ring

/-- Clear the successive central-binomial denominators from the difference of two
terms of the recurrence. The numerator is positive, and its size grows with
the separation of the indices. -/
private theorem difference_numerator (N C : ℕ) (hN : 0 < N) (d : ℕ) (hC : N + d ≤ C) :
    ∃ E T A : ℕ, 0 < T ∧ A ≤ T ∧ (0 < d → 0 < A) ∧ T ≤ (12 * C)^d ∧
      N.centralBinom * T = E * 3^d * (N + d).centralBinom ∧
      (N.centralBinom : ℤ) * A = (E : ℤ) * (-1)^(N + d) * (3^d * S (N + d) - 4^d * S N) := by
  induction d with
  | zero => exact ⟨1, 1, 0, by decide, by decide, by omega, by simp, by simp, by simp⟩
  | succ d ih =>
    obtain ⟨E,T,A,hT,hAT,_,hbound,hprod,hcoeff⟩ := ih (by omega)
    let m := N + d
    have hm : 0 < m := by dsimp [m]; omega
    have hdiff : (m + 1) * A < (2 * m + 1) * T := by
      calc
        _ ≤ (m + 1) * T := Nat.mul_le_mul_left _ hAT
        _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) hT
    let T' := 6 * (2 * m + 1) * T
    let A' := 4 * ((2 * m + 1) * T - (m + 1) * A)
    refine ⟨(m + 1) * E, T', A', by dsimp [T']; positivity, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [A',T']
      calc
        _ ≤ 4 * ((2 * m + 1) * T) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
        _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    · intro _
      dsimp [A']
      exact Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hdiff)
    · calc
        T' = 6 * (2 * m + 1) * T := rfl
        _ ≤ (12 * C) * (12 * C)^d := Nat.mul_le_mul (by dsimp [m]; omega) hbound
        _ = _ := by rw [pow_succ']
    · change N.centralBinom * (6 * (2 * m + 1) * T) = ((m + 1) * E) * 3^(d + 1) * (m + 1).centralBinom
      calc
        _ = 6 * (2 * m + 1) * (N.centralBinom * T) := by ring
        _ = (E * 3^d * 3) * (2 * (2 * m + 1) * m.centralBinom) := by rw [hprod]; dsimp [m]; ring
        _ = _ := by rw [← Nat.succ_mul_centralBinom_succ, pow_succ]; ring
    · change (N.centralBinom : ℤ) * (A' : ℕ) =
        (((m + 1) * E : ℕ) : ℤ) * (-1)^(m + 1) * (3^(d + 1) * S (m + 1) - 4^(d + 1) * S N)
      have hD : (-1 : ℤ)^(m + 1) * (3^(d + 1) * S (m + 1) - 4^(d + 1) * S N) =
          2 * 3^d * (Nat.centralBinom (m + 1) : ℤ) -
            4 * ((-1 : ℤ)^m * (3^d * S m - 4^d * S N)) := by
        have hr := recurrence_cast (R := ℤ) m
        have hs : ((-1:ℤ)^m)^2 = 1 := by rw [← pow_mul, Nat.mul_comm m 2, pow_mul]; norm_num
        simp only [Int.cast_id, pow_succ (-1:ℤ)] at hr
        rw [pow_succ (-1:ℤ), pow_succ (3:ℤ), pow_succ (4:ℤ)]
        linear_combination -(-1:ℤ)^m * 3^d * hr + 2 * 3^d * (Nat.centralBinom (m + 1) : ℤ) * hs
      have hprodZ := congrArg (fun a : ℕ => (a : ℤ)) hprod
      have hcentral := congrArg (fun a : ℕ => (a : ℤ)) (Nat.succ_mul_centralBinom_succ m)
      push_cast at hprodZ hcentral
      change (N.centralBinom : ℤ) * T = (E : ℤ) * 3^d * (m.centralBinom : ℤ) at hprodZ
      change (N.centralBinom : ℤ) * A = (E : ℤ) * (-1)^m * (3^d * S m - 4^d * S N) at hcoeff
      rw [mul_assoc _ ((-1:ℤ)^(m + 1)), hD]
      dsimp only [A']
      rw [Nat.cast_mul, Nat.cast_sub hdiff.le]
      push_cast
      linear_combination 4 * (2 * (m:ℤ) + 1) * hprodZ - 4 * ((m:ℤ) + 1) * hcoeff - 2 * (E:ℤ) * 3^d * hcentral

private theorem central_single_factor {p N : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hl : N < 2 * p) (hu : 3 * p < 2 * N) :
    p ∣ N.centralBinom ∧ ¬ p^2 ∣ N.centralBinom := by
  let j := 2 * p - N
  have hj : 0 < j := by dsimp [j]; omega
  have hlt : 2 * j < p := by dsimp [j]; omega
  have hm : 2 * p - j=N := by dsimp [j]; omega
  have hdiv := prime_dvd_reflected (p := p) hj hlt
  rw [hm] at hdiv
  refine ⟨hdiv, ?_⟩
  intro hex
  have h0 : p ∣ N.centralBinom / p := by
    obtain ⟨b,hb⟩ := hex
    rw [hb, sq, mul_assoc, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
    exact dvd_mul_right _ _
  have href := reflected_central hp j hj hlt
  rw [hm, (ZMod.natCast_eq_zero_iff _ _).mpr h0, mul_zero] at href
  have h3 : (3 : ZMod p) ≠ 0 := small_nonzero (by decide : 0 < 3) hp
  have h12 : (12 : ZMod p) ≠ 0 := by
    rw [show (12 : ZMod p)=3 * 4 by ring]
    exact mul_ne_zero h3 (four_nonzero hp)
  exact h12 (by linear_combination href)

/-- At most 2h primes in the first interval can divide both S_N and S_{N+h}
to order at least two. -/
theorem shared_square_bound (N h : ℕ) (hN : 200 ≤ N) (hh : 0 < h) (hhN : h ≤ N)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ N < 2 * p ∧ 3 * p < 2 * N ∧
      (p : ℤ)^2 ∣ S N ∧ (p : ℤ)^2 ∣ S (N + h)) : P.card ≤ 2 * h := by
  obtain ⟨E,T,A,_,hAT,hA,hbound,_,hcoeff⟩ :=
    difference_numerator N (N + h) (by omega) h (by omega)
  have hApos := hA hh
  have sub : P ⊆ A.primeFactors := by
    intro p hp
    obtain ⟨hprime, hl, hu, hfirst, hlast⟩ := hP p hp
    let : Fact p.Prime := ⟨hprime⟩
    obtain ⟨hpB, hpB2⟩ := central_single_factor (by omega) hl hu
    have hprodZ : (p : ℤ)^2 ∣ (N.centralBinom : ℤ) * A := by
      rw [hcoeff]
      exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right hlast _) (dvd_mul_of_dvd_right hfirst _)) _
    have hprodN : p^2 ∣ N.centralBinom * A := by exact_mod_cast hprodZ
    obtain ⟨q, hq⟩ := hpB
    rw [hq, sq, mul_assoc, mul_dvd_mul_iff_left hprime.ne_zero] at hprodN
    rw [hq, sq, mul_dvd_mul_iff_left hprime.ne_zero] at hpB2
    exact Nat.mem_primeFactors.mpr ⟨hprime, (hprime.dvd_mul.mp hprodN).resolve_left hpB2, hApos.ne'⟩
  have hprod := (Finset.prod_dvd_prod_of_subset P A.primeFactors (fun k : ℕ => k) sub).trans A.prod_primeFactors_dvd
  have lower : (N/2)^P.card ≤ ∏ p ∈ P, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => by have := (hP p hp).2.1; omega
  have h72 : 72 * (N/2) ≤ (N/2) * (N/2) := Nat.mul_le_mul_right (N/2) (by omega)
  have size : 12 * (N + h) ≤ (N/2)^2 := by
    have : N ≤ 3 * (N/2) := by omega
    rw [sq]
    omega
  have hpows : (N/2)^P.card ≤ (N/2)^(2 * h) := calc
    _ ≤ ∏ p ∈ P, p := lower
    _ ≤ A := Nat.le_of_dvd hApos hprod
    _ ≤ T := hAT
    _ ≤ (12 * (N + h))^h := hbound
    _ ≤ ((N/2)^2)^h := Nat.pow_le_pow_left size h
    _ = _ := (pow_mul ..).symm
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < N/2)).mp hpows

/-- For each interval prime, the zero set of the explicit residue is exactly the
set where the second prime factor divides the original sum. -/
theorem exact_prime_iff {p N : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hl : N < 2 * p) (hu : 3 * p < 2 * N) :
    ((p : ℤ) ∣ S N ∧ ¬ (p : ℤ)^2 ∣ S N) ↔ (((((3 : ℤ)^p - 3) / (p : ℤ) : ℤ) : ZMod p) +
      6 * ∑ i ∈ Finset.range (2 * p - 1 - N), (-4 * (3 : ZMod p)⁻¹)^(i + 1) *
        (((i + 1 : ℕ) : ZMod p) * (Nat.centralBinom (i + 1) : ZMod p))⁻¹) ≠ 0 := by
  let d := 2 * p - 1 - N
  obtain ⟨t, ht, hr⟩ := residue_of_offset hp d (by dsimp [d]; omega)
  rw [show 2 * p - 1 - d = N by dsimp [d]; omega] at ht
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have h3 : (3 : ZMod p) ≠ 0 := small_nonzero (by decide : 0 < 3) hp
  have hz : (4 * (3 : ZMod p)⁻¹)^d ≠ 0 := pow_ne_zero d (mul_ne_zero (four_nonzero hp) (inv_ne_zero h3))
  rw [← hr, ht, sq, mul_dvd_mul_iff_left hp']
  simp only [dvd_mul_right, true_and, ne_eq, mul_eq_zero, hz, false_or,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Consecutive offsets differ by a nonzero inverse-binomial term. -/
theorem successive_residues_ne {p : ℕ} [Fact p.Prime] (hp : 3 < p) (d : ℕ)
    (hd : 2 * (d + 1) < p) :
    let r (k : ℕ) := ((((3 : ℤ)^p - 3) / (p : ℤ) : ℤ) : ZMod p) +
      6 * ∑ i ∈ Finset.range k, (-4 * (3 : ZMod p)⁻¹)^(i + 1) *
        (((i + 1 : ℕ) : ZMod p) * (Nat.centralBinom (i + 1) : ZMod p))⁻¹
    r (d + 1) ≠ r d := by
  have h2 : (2 : ZMod p) ≠ 0 := small_nonzero (p := p) (a := 2) (by decide) (Nat.lt_trans (by decide : 2 < 3) hp)
  have h3 : (3 : ZMod p) ≠ 0 := small_nonzero (by decide : 0 < 3) hp
  have h6 : (6 : ZMod p) ≠ 0 := by rw [show (6 : ZMod p)=2 * 3 by ring]; exact mul_ne_zero h2 h3
  have h12 : (12 : ZMod p) ≠ 0 := by rw [show (12 : ZMod p)=3 * 4 by ring]; exact mul_ne_zero h3 (four_nonzero hp)
  have hden : ((d + 1 : ℕ) : ZMod p) * (Nat.centralBinom (d + 1) : ZMod p) ≠ 0 := by
    intro hz
    have he := reflected_central hp (d + 1) (by omega) hd
    rw [hz, zero_mul] at he
    exact h12 (by linear_combination he)
  have hterm := mul_ne_zero h6 (mul_ne_zero
    (pow_ne_zero (d + 1) (mul_ne_zero (neg_ne_zero.mpr (four_nonzero hp)) (inv_ne_zero h3)))
    (inv_ne_zero hden))
  intro r he
  dsimp only [r] at he
  rw [sum_range_succ] at he
  apply hterm
  linear_combination he

/-- A prime in both intervals witnesses at least one of the two adjacent indices. -/
theorem adjacent_indices {p N : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hl : N + 1 < 2 * p) (hu : 3 * p < 2 * N) :
    ((p : ℤ) ∣ S N ∧ ¬ (p : ℤ)^2 ∣ S N) ∨
      ((p : ℤ) ∣ S (N + 1) ∧ ¬ (p : ℤ)^2 ∣ S (N + 1)) := by
  let d := 2 * p - 1 - (N + 1)
  have hne := successive_residues_ne hp d (by dsimp [d]; omega)
  let r (k : ℕ) := ((((3 : ℤ)^p - 3) / (p : ℤ) : ℤ) : ZMod p) +
      6 * ∑ i ∈ Finset.range k, (-4 * (3 : ZMod p)⁻¹)^(i + 1) *
        (((i + 1 : ℕ) : ZMod p) * (Nat.centralBinom (i + 1) : ZMod p))⁻¹
  by_cases hz : r d = 0
  · left
    apply (exact_prime_iff hp (by omega) hu).mpr
    rw [show 2 * p - 1 - N=d + 1 by dsimp [d]; omega]
    exact fun h => hne (h.trans hz.symm)
  · right
    exact (exact_prime_iff hp hl (by omega)).mpr hz

private theorem divides_in_interval {p N : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hl : N < 2 * p) (hu : 3 * p < 2 * N) : (p : ℤ) ∣ S N := by
  let d := 2 * p - 1 - N
  obtain ⟨t, ht, _⟩ := residue_of_offset hp d (by dsimp [d]; omega)
  rw [show 2 * p - 1 - d=N by dsimp [d]; omega] at ht
  exact ⟨t,ht⟩

/-- Two exceptional indices N and N+h force at most 3h primes in the first
interval. At most h leave the interval, and at most 2h can have their squares
dividing both sums. -/
theorem gap_between_exceptions (N h : ℕ) (hN : 200 ≤ N) (hh : 0 < h) (hle : h ≤ N)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ N < 2 * p ∧ 3 * p < 2 * N ∧
      (p : ℤ) ∣ S N ∧ ¬ (p : ℤ)^2 ∣ S N)
    (hbad' : ¬ ∃ p : ℕ, p.Prime ∧ N + h < 2 * p ∧ 3 * p < 2 * (N + h) ∧
      (p : ℤ) ∣ S (N + h) ∧ ¬ (p : ℤ)^2 ∣ S (N + h)) :
    ((Finset.range (N + 1)).filter fun p => p.Prime ∧ N < 2 * p ∧ 3 * p < 2 * N).card ≤ 3 * h := by
  let I := (Finset.range (N + 1)).filter fun p => p.Prime ∧ N < 2 * p ∧ 3 * p < 2 * N
  let J := I.filter fun p => N + h < 2 * p
  have sub : J ⊆ I := filter_subset _ _
  have large : J.card ≤ 2 * h := by
    apply shared_square_bound N h hN hh hle
    intro p hJ
    obtain ⟨hI, hlow'⟩ := mem_filter.mp hJ
    obtain ⟨_, hpr, hlow, hupp⟩ := mem_filter.mp hI
    let : Fact p.Prime := ⟨hpr⟩
    have hp : 3 < p := by omega
    have hupp' : 3 * p < 2 * (N + h) := by omega
    refine ⟨hpr, hlow, hupp, ?_, ?_⟩
    · by_contra he
      exact hbad ⟨p, hpr, hlow, hupp, divides_in_interval hp hlow hupp, he⟩
    · by_contra he
      exact hbad' ⟨p, hpr, hlow', hupp', divides_in_interval hp hlow' hupp', he⟩
  have small : (I \ J).card ≤ h := by
    have included : I \ J ⊆ Ioc (N/2) ((N + h)/2) := by
      intro p hdiff
      obtain ⟨hi, hj⟩ := mem_sdiff.mp hdiff
      have hlow := (mem_filter.mp hi).2.2.1
      have he : ¬ N + h < 2 * p := fun hx => hj (mem_filter.mpr ⟨hi, hx⟩)
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    have hc := card_le_card included
    rw [Nat.card_Ioc] at hc
    omega
  change I.card ≤ _
  have he := card_sdiff_add_card_eq_card sub
  omega

/-- A lower bound for the number of interval primes, given by the prime number theorem. -/
def H1 : Prop := ∃ M : ℕ, ∀ N ≥ M,
  2 + N / (5 * Nat.log 2 N) ≤
    ((Finset.range (N + 1)).filter fun p => p.Prime ∧ N < 2 * p ∧ 3 * p < 2 * N).card

/-- An upper bound for the number of collisions between the base-three Fermat
quotient and the inverse central-binomial sums in the same interval. -/
def H2 : Prop := ∃ M : ℕ, ∀ N ≥ M,
  ((Finset.range (N + 1)).filter fun p => p.Prime ∧ N < 2 * p ∧ 3 * p < 2 * N ∧
    ((((3 : ℤ)^p - 3) / (p : ℤ) : ℤ) : ZMod p) +
      6 * ∑ i ∈ Finset.range (2 * p - 1 - N), (-4 * (3 : ZMod p)⁻¹)^(i + 1) *
        (((i + 1 : ℕ) : ZMod p) * (Nat.centralBinom (i + 1) : ZMod p))⁻¹ = 0).card <
    2 + N / (5 * Nat.log 2 N)

/-- The prime-counting hypothesis alone gives a multiplicity-one witness at N or N+1. -/
theorem eventually_one_of_neighbors (h1 : H1) :
    ∃ M : ℕ, ∀ N ≥ M, ∃ n : ℕ, (n = N ∨ n = N + 1) ∧
      ∃ p : ℕ, p.Prime ∧ n < 2 * p ∧ 3 * p < 2 * n ∧
        (p : ℤ) ∣ S n ∧ ¬ (p : ℤ)^2 ∣ S n := by
  obtain ⟨M, hm⟩ := h1
  refine ⟨max M 8, ?_⟩
  intro N hn
  have count := hm N (by omega)
  have hcard : ({(N + 1)/2} : Finset ℕ).card <
      ((Finset.range (N + 1)).filter fun p => p.Prime ∧ N < 2 * p ∧ 3 * p < 2 * N).card := by
    rw [card_singleton]
    exact (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right 2 _)).trans_le count
  obtain ⟨p, hmem, hnot⟩ := exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨_, hprime, hlo, hup⟩ := mem_filter.mp hmem
  have hne := mt mem_singleton.mpr hnot
  let : Fact p.Prime := ⟨hprime⟩
  have hh : N + 1 < 2 * p := by omega
  obtain hs | hs := adjacent_indices (by omega) hh hup
  · exact ⟨N, Or.inl rfl, p, hprime, hlo, hup, hs⟩
  · exact ⟨N + 1, Or.inr rfl, p, hprime, hh, by omega, hs⟩

/-- The prime-counting bound alone leaves at most 1 + 15 log₂(2X) exceptional
indices in each sufficiently large dyadic interval. -/
theorem few_exceptions_in_dyadic_interval (h1 : H1) :
    ∃ M : ℕ, ∀ X ≥ M,
      ((Finset.Icc X (2 * X)).filter fun n => ¬ ∃ p ∈ Finset.range (n + 1),
        p.Prime ∧ n < 2 * p ∧ 3 * p < 2 * n ∧ (p : ℤ) ∣ S n ∧ ¬ (p : ℤ)^2 ∣ S n).card
        ≤ 15 * Nat.log 2 (2 * X) + 1 := by
  classical
  obtain ⟨M, hm⟩ := h1
  refine ⟨max M 200, ?_⟩
  intro X hx
  let K := 15 * Nat.log 2 (2 * X)
  let B := (Finset.Icc X (2 * X)).filter fun n => ¬ ∃ p ∈ Finset.range (n + 1),
        p.Prime ∧ n < 2 * p ∧ 3 * p < 2 * n ∧ (p : ℤ) ∣ S n ∧ ¬ (p : ℤ)^2 ∣ S n
  let f := fun n : ℕ => (n - X) * K/X
  have hx0 : 0 < X := by omega
  have data {n : ℕ} (hn : n ∈ B) : (X ≤ n ∧ n ≤ 2 * X) ∧
      ¬ ∃ p : ℕ, p.Prime ∧ n < 2 * p ∧ 3 * p < 2 * n ∧ (p : ℤ) ∣ S n ∧ ¬ (p : ℤ)^2 ∣ S n := by
    obtain ⟨hi,hb⟩ := mem_filter.mp hn
    refine ⟨mem_Icc.mp hi, ?_⟩
    rintro ⟨p,hp,hl,hu,he⟩
    exact hb ⟨p, mem_range.mpr (by omega), hp, hl, hu, he⟩
  have inc {a b : ℕ} (ha : a ∈ B) (hb : b ∈ B) (hab : a < b) : f a < f b := by
    obtain ⟨⟨haX,ha2⟩,hba⟩ := data ha
    obtain ⟨⟨hbX,hb2⟩,hbb⟩ := data hb
    let d := b - a
    have he : a + d=b := by dsimp [d]; omega
    have hg := gap_between_exceptions a d (by omega) (by dsimp [d]; omega)
      (by dsimp [d]; omega) hba (he.symm ▸ hbb)
    have hc := (hm a (by omega)).trans hg
    let L := 5 * Nat.log 2 a
    have hL : 0 < L := Nat.mul_pos (by decide) (Nat.log_pos (by decide) (by omega))
    have hr := Nat.mod_lt a hL
    have hrec := Nat.div_add_mod a L
    change 2 + a/L ≤ 3 * d at hc
    have hs : X ≤ (3 * d) * L := by
      calc
        X ≤ a := haX
        _ ≤ (a/L + 1) * L := by rw [add_mul, one_mul, mul_comm (a/L) L]; omega
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have hscale : X ≤ d * K := calc
      _ ≤ (3 * d) * L := hs
      _ = d * (15 * Nat.log 2 a) := by dsimp [L]; ring
      _ ≤ d * K := Nat.mul_le_mul_left d (Nat.mul_le_mul_left 15 (Nat.log_mono_right ha2))
    change (a - X) * K/X + 1 ≤ (b - X) * K/X
    apply (Nat.le_div_iff_mul_le hx0).mpr
    calc
      _ = ((a - X) * K/X) * X + X := by rw [add_mul, one_mul]
      _ ≤ (a - X) * K + d * K := Nat.add_le_add (Nat.div_mul_le_self ..) hscale
      _ = (b - X) * K := by rw [← add_mul, show a - X + d=b - X by dsimp [d]; omega]
  have hc : B.card ≤ (range (K + 1)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro n hn
      have h := (data hn).1
      apply mem_range.mpr
      change (n - X) * K/X < K + 1
      exact Nat.lt_succ_of_le ((Nat.div_le_div_right (Nat.mul_le_mul_right K (by omega : n - X ≤ X))).trans
        (by rw [Nat.mul_div_cancel_left _ hx0]))
    · intro a ha b hb hh
      rcases lt_trichotomy a b with hab | hab | hba
      · exact False.elim ((inc ha hb hab).ne hh)
      · exact hab
      · exact False.elim ((inc hb ha hba).ne hh.symm)
  simpa only [card_range] using hc

theorem main : H1 → H2 → type_of% @OMA.S_mo_59653.main := by
  rintro ⟨M, hm⟩ ⟨L, hl⟩
  refine ⟨max (max M L) 8, ?_⟩
  intro N hn
  obtain ⟨p, hi, he⟩ := Finset.exists_mem_notMem_of_card_lt_card
    ((hl N (by omega)).trans_le (hm N (by omega)))
  obtain ⟨hr, hprime, hlow, hupp⟩ := Finset.mem_filter.mp hi
  let : Fact p.Prime := ⟨hprime⟩
  refine ⟨p, hprime, hlow, hupp, (exact_prime_iff (by omega) hlow hupp).mpr ?_⟩
  exact fun hz => he (Finset.mem_filter.mpr ⟨hr, hprime, hlow, hupp, hz⟩)

end OMA.R_mo_59653_R1
