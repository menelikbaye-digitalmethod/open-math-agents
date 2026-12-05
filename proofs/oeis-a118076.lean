import OMAStatements.S_oeis_a118076
import Mathlib

namespace OMA.A118076Proof

open OMA.S_oeis_a118076

/-- Repeated squaring modulo `M`: computes `a ^ (2 ^ k) % M` without large powers. -/
private def sqPow (a M : ℕ) : ℕ → ℕ
  | 0 => a % M
  | k + 1 => (sqPow a M k * sqPow a M k) % M

private lemma sqPow_eq (a M k : ℕ) : sqPow a M k = a ^ (2 ^ k) % M := by
  induction k with
  | zero => simp [sqPow]
  | succ k ih =>
    simp only [sqPow, ih, Nat.mul_mod_mod, Nat.mod_mul_mod]
    rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring, pow_add]

/-- Period-12 reduction of `k ≥ 1` into `{1, ..., 13}` preserving `2^k mod 1260` for `k ≥ 2`. -/
private def reduceK (k : ℕ) : ℕ :=
  if k < 14 then k else 2 + (k - 2) % 12

private lemma reduceK_bounds {k : ℕ} (hk : 1 ≤ k) : 1 ≤ reduceK k ∧ reduceK k < 14 := by
  unfold reduceK
  split_ifs <;> omega

private lemma two_pow_period (k : ℕ) (hk : 2 ≤ k) : 2 ^ (k + 12) ≡ 2 ^ k [MOD 1260] := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
  clear hk
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show t + 1 + 2 + 12 = (t + 2 + 12) + 1 by omega, show t + 1 + 2 = (t + 2) + 1 by omega,
      pow_succ, pow_succ]
    exact ih.mul_right 2

private lemma two_pow_reduceK {k : ℕ} (hk : 2 ≤ k) : 2 ^ k ≡ 2 ^ reduceK k [MOD 1260] := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hlt : k < 14
    · simp only [reduceK, if_pos hlt]; rfl
    · have hk12 : 2 ≤ k - 12 := by omega
      have hstep : 2 ^ k ≡ 2 ^ (k - 12) [MOD 1260] := by
        have := two_pow_period (k - 12) hk12
        rw [show k - 12 + 12 = k by omega] at this
        exact this
      have hred : reduceK k = reduceK (k - 12) := by
        unfold reduceK
        by_cases hlt' : k - 12 < 14
        · rw [if_neg hlt, if_pos hlt']
          have : k - 2 = (k - 12 - 2) + 12 := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [if_neg hlt, if_neg hlt']
          have : k - 2 = (k - 12 - 2) + 12 := by omega
          rw [this, Nat.add_mod_right]
      rw [hred]
      exact hstep.trans (ih (k - 12) (by omega) hk12)

/-- For any prime power `p^e` with `e ≤ 2` and `φ(p^e) ∣ 1260`, `q^(2^k) ≡ q^(2^(reduceK k)) [MOD p^e]`
for every `q : ℕ` and every `k ≥ 1`. -/
private lemma pow_two_pow_reduceK {p e q k : ℕ} (hp : p.Prime) (he : 1 ≤ e) (he2 : e ≤ 2)
    (hphi : Nat.totient (p ^ e) ∣ 1260) (hk : 1 ≤ k) :
    q ^ (2 ^ k) ≡ q ^ (2 ^ reduceK k) [MOD p ^ e] := by
  by_cases hk1 : k = 1
  · subst hk1; simp only [reduceK, show (1 : ℕ) < 14 by omega, ↓reduceIte]; rfl
  have hk2 : 2 ≤ k := by omega
  by_cases hdvd : p ∣ q
  · -- Both exponents are ≥ 2 ≥ e, so both powers are 0 mod p^e!
    have hpe_dvd : ∀ m : ℕ, 1 ≤ m → p ^ e ∣ q ^ (2 ^ m) := by
      intro m hm
      have h2m : e ≤ 2 ^ m := by
        have : 2 ≤ 2 ^ m := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
        omega
      exact (pow_dvd_pow_of_dvd hdvd e).trans (Nat.pow_dvd_pow q h2m)
    have h1 : q ^ (2 ^ k) % p ^ e = 0 := Nat.mod_eq_zero_of_dvd (hpe_dvd k hk)
    have h2 : q ^ (2 ^ reduceK k) % p ^ e = 0 :=
      Nat.mod_eq_zero_of_dvd (hpe_dvd (reduceK k) (reduceK_bounds hk).1)
    exact h1.trans h2.symm
  · have hcop : Nat.Coprime q (p ^ e) := (hp.coprime_iff_not_dvd.mpr hdvd).symm.pow_right e
    have h1260 : q ^ 1260 ≡ 1 [MOD p ^ e] := by
      rcases hphi with ⟨c, hc⟩
      rw [hc, pow_mul]
      simpa using (Nat.ModEq.pow_totient hcop).pow c
    have hexp : 2 ^ reduceK k ≤ 2 ^ k := by
      have : reduceK k ≤ k := by unfold reduceK; split_ifs <;> omega
      exact Nat.pow_le_pow_right (by omega) this
    have hmod := two_pow_reduceK hk2
    have hdvd1260 : 1260 ∣ (2 ^ k - 2 ^ reduceK k) := by
      have h1 : (2 ^ k) % 1260 = (2 ^ reduceK k) % 1260 := hmod
      omega
    rcases hdvd1260 with ⟨t, ht⟩
    have hdecomp : 2 ^ k = 2 ^ reduceK k + 1260 * t := by omega
    rw [hdecomp, pow_add, pow_mul]
    have ht1 : (q ^ 1260) ^ t ≡ 1 ^ t [MOD p ^ e] := h1260.pow t
    rw [one_pow] at ht1
    simpa [mul_one] using (Nat.ModEq.refl (q ^ (2 ^ reduceK k))).mul ht1

private lemma sigmaPow_eq_sigma (m n : ℕ) : sigmaPow m n = ArithmeticFunction.sigma m n := rfl

private lemma sigmaPow_mul {m a b : ℕ} (hcop : Nat.Coprime a b) :
    sigmaPow m (a * b) = sigmaPow m a * sigmaPow m b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop

private lemma sigmaPow_prime {m p : ℕ} (hp : p.Prime) :
    sigmaPow m p = 1 + p ^ m := by
  unfold sigmaPow
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, one_pow]

private lemma sigmaPow_prime_sq {m p : ℕ} (hp : p.Prime) :
    sigmaPow m (p ^ 2) = 1 + p ^ m + (p ^ 2) ^ m := by
  unfold sigmaPow
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Function.Embedding.coeFn_mk, pow_zero, pow_one, one_pow]

/-- Modular evaluation of `σ_{2^k}(q^a) mod M` using `sqPow` at `r = reduceK k`. -/
private def sigmaPrimePowMod (q a M r : ℕ) : ℕ :=
  if a = 1 then (1 + sqPow q M r) % M
  else (1 + sqPow q M r + sqPow (q * q) M r) % M

private lemma sigmaPow_prime_modEq {p e q k : ℕ} (hp : p.Prime) (he : 1 ≤ e) (he2 : e ≤ 2)
    (hphi : Nat.totient (p ^ e) ∣ 1260) (hq : q.Prime) (hk : 1 ≤ k) :
    sigmaPow (2 ^ k) q ≡ sigmaPrimePowMod q 1 (p ^ e) (reduceK k) [MOD p ^ e] := by
  rw [sigmaPow_prime hq]
  simp only [sigmaPrimePowMod, ↓reduceIte, sqPow_eq]
  have h1 := pow_two_pow_reduceK (q := q) hp he he2 hphi hk
  exact ((Nat.ModEq.refl 1).add (h1.trans (Nat.mod_modEq _ _).symm)).trans (Nat.mod_modEq _ _).symm

private lemma sigmaPow_prime_sq_modEq {p e q k : ℕ} (hp : p.Prime) (he : 1 ≤ e) (he2 : e ≤ 2)
    (hphi : Nat.totient (p ^ e) ∣ 1260) (hq : q.Prime) (hk : 1 ≤ k) :
    sigmaPow (2 ^ k) (q ^ 2) ≡ sigmaPrimePowMod q 2 (p ^ e) (reduceK k) [MOD p ^ e] := by
  rw [sigmaPow_prime_sq hq]
  simp only [sigmaPrimePowMod, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, sqPow_eq, pow_two]
  have h1 := pow_two_pow_reduceK (q := q) hp he he2 hphi hk
  have h2 := pow_two_pow_reduceK (q := q * q) hp he he2 hphi hk
  have h12 : 1 + q ^ (2 ^ k) + (q * q) ^ (2 ^ k) ≡
      1 + q ^ (2 ^ reduceK k) % p ^ e + (q * q) ^ (2 ^ reduceK k) % p ^ e [MOD p ^ e] :=
    ((Nat.ModEq.refl 1).add (h1.trans (Nat.mod_modEq _ _).symm)).add
      (h2.trans (Nat.mod_modEq _ _).symm)
  exact h12.trans (Nat.mod_modEq _ _).symm

/-- Product of modular prime-power sigma values for a factor list `[(q, a), ...]`. -/
private def sigmaFacMod (fac : List (ℕ × ℕ)) (M r : ℕ) : ℕ :=
  fac.foldl (fun acc qa => (acc * sigmaPrimePowMod qa.1 qa.2 M r) % M) 1

private lemma checkAllR (fac : List (ℕ × ℕ)) (M : ℕ) :
    (∀ r ∈ List.range 14, 1 ≤ r → sigmaFacMod fac M r = 0) →
    ∀ r : ℕ, 1 ≤ r → r < 14 → sigmaFacMod fac M r = 0 := by
  intro h r hr1 hr14
  exact h r (List.mem_range.mpr hr14) hr1

/-- Factoring helper for `n = 84 = 2^2 * 3 * 7`. -/
private lemma dvd_84 (k : ℕ) (hk : 1 ≤ k) : 84 ∣ sigmaPow (2 ^ k) 84 := by
  have h84 : sigmaPow (2 ^ k) 84 = sigmaPow (2 ^ k) (2 ^ 2) * sigmaPow (2 ^ k) 3 * sigmaPow (2 ^ k) 7 := by
    rw [show (84 : ℕ) = 2 ^ 2 * 3 * 7 by norm_num,
        sigmaPow_mul (by decide : Nat.Coprime (2 ^ 2 * 3) 7),
        sigmaPow_mul (by decide : Nat.Coprime (2 ^ 2) 3)]
  rw [h84]
  have hstep : ∀ p e : ℕ, p.Prime → 1 ≤ e → e ≤ 2 → Nat.totient (p ^ e) ∣ 1260 →
      (∀ r ∈ List.range 14, 1 ≤ r → sigmaFacMod [(2, 2), (3, 1), (7, 1)] (p ^ e) r = 0) →
      p ^ e ∣ sigmaPow (2 ^ k) (2 ^ 2) * sigmaPow (2 ^ k) 3 * sigmaPow (2 ^ k) 7 := by
    intro p e hp he he2 hphi hchk
    have hr := reduceK_bounds hk
    have h0 := hchk (reduceK k) (List.mem_range.mpr hr.2) hr.1
    have h2 := sigmaPow_prime_sq_modEq hp he he2 hphi (by decide : Nat.Prime 2) hk
    have h3 := sigmaPow_prime_modEq hp he he2 hphi (by decide : Nat.Prime 3) hk
    have h7 := sigmaPow_prime_modEq hp he he2 hphi (by decide : Nat.Prime 7) hk
    have hmul := (h2.mul h3).mul h7
    rw [Nat.dvd_iff_mod_eq_zero]
    have hfold : sigmaFacMod [(2, 2), (3, 1), (7, 1)] (p ^ e) (reduceK k) =
        (sigmaPrimePowMod 2 2 (p ^ e) (reduceK k) * sigmaPrimePowMod 3 1 (p ^ e) (reduceK k) *
          sigmaPrimePowMod 7 1 (p ^ e) (reduceK k)) % p ^ e := by
      simp [sigmaFacMod, Nat.mod_mul_mod]
    rw [hfold] at h0
    exact Eq.trans hmul h0
  have hd4 := hstep 2 2 (by decide) (by omega) (by omega) (by decide) (by decide)
  have hd3 := hstep 3 1 (by decide) (by omega) (by omega) (by decide) (by decide)
  have hd7 := hstep 7 1 (by decide) (by omega) (by omega) (by decide) (by decide)
  rw [show (84 : ℕ) = 2 ^ 2 * 3 ^ 1 * 7 ^ 1 by norm_num]
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide)
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hd4 hd3) hd7

private lemma totient_pow_one_dvd {p : ℕ} (hp : p.Prime) (h : p - 1 ∣ 1260) :
    Nat.totient (p ^ 1) ∣ 1260 := by
  rw [pow_one, Nat.totient_prime hp]; exact h

private lemma totient_49_dvd : Nat.totient (7 ^ 2) ∣ 1260 := by
  rw [Nat.totient_prime_pow (by decide : Nat.Prime 7) (by omega)]; norm_num

/-- Generic helper for 5-factor numbers `n = 2^2 * 3^2 * 7^2 * p1 * p2`. -/
private lemma dvd_five {n p1 p2 : ℕ} (hn : n = 2 ^ 2 * 3 ^ 2 * 7 ^ 2 * p1 * p2)
    (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hcop1 : Nat.Coprime (2 ^ 2 * 3 ^ 2 * 7 ^ 2) p1)
    (hcop2 : Nat.Coprime (2 ^ 2 * 3 ^ 2 * 7 ^ 2 * p1) p2)
    (hphi1 : p1 - 1 ∣ 1260) (hphi2 : p2 - 1 ∣ 1260)
    (h4 : ∀ r ∈ List.range 14, 1 ≤ r → sigmaFacMod [(2, 2), (3, 2), (7, 2), (p1, 1), (p2, 1)] (2 ^ 2) r = 0)
    (h9 : ∀ r ∈ List.range 14, 1 ≤ r → sigmaFacMod [(2, 2), (3, 2), (7, 2), (p1, 1), (p2, 1)] (3 ^ 2) r = 0)
    (h49 : ∀ r ∈ List.range 14, 1 ≤ r → sigmaFacMod [(2, 2), (3, 2), (7, 2), (p1, 1), (p2, 1)] (7 ^ 2) r = 0)
    (hc1 : ∀ r ∈ List.range 14, 1 ≤ r → sigmaFacMod [(2, 2), (3, 2), (7, 2), (p1, 1), (p2, 1)] (p1 ^ 1) r = 0)
    (hc2 : ∀ r ∈ List.range 14, 1 ≤ r → sigmaFacMod [(2, 2), (3, 2), (7, 2), (p1, 1), (p2, 1)] (p2 ^ 1) r = 0)
    (k : ℕ) (hk : 1 ≤ k) : n ∣ sigmaPow (2 ^ k) n := by
  have hsig : sigmaPow (2 ^ k) n =
      sigmaPow (2 ^ k) (2 ^ 2) * sigmaPow (2 ^ k) (3 ^ 2) * sigmaPow (2 ^ k) (7 ^ 2) *
      sigmaPow (2 ^ k) p1 * sigmaPow (2 ^ k) p2 := by
    rw [hn, sigmaPow_mul hcop2, sigmaPow_mul hcop1,
        sigmaPow_mul (by decide : Nat.Coprime (2 ^ 2 * 3 ^ 2) (7 ^ 2)),
        sigmaPow_mul (by decide : Nat.Coprime (2 ^ 2) (3 ^ 2))]
  rw [hsig]
  have hstep : ∀ p e : ℕ, p.Prime → 1 ≤ e → e ≤ 2 → Nat.totient (p ^ e) ∣ 1260 →
      (∀ r ∈ List.range 14, 1 ≤ r → sigmaFacMod [(2, 2), (3, 2), (7, 2), (p1, 1), (p2, 1)] (p ^ e) r = 0) →
      p ^ e ∣ sigmaPow (2 ^ k) (2 ^ 2) * sigmaPow (2 ^ k) (3 ^ 2) * sigmaPow (2 ^ k) (7 ^ 2) *
        sigmaPow (2 ^ k) p1 * sigmaPow (2 ^ k) p2 := by
    intro p e hp he he2 hphi hchk
    have hr := reduceK_bounds hk
    have h0 := hchk (reduceK k) (List.mem_range.mpr hr.2) hr.1
    have ha := sigmaPow_prime_sq_modEq hp he he2 hphi (by decide : Nat.Prime 2) hk
    have hb := sigmaPow_prime_sq_modEq hp he he2 hphi (by decide : Nat.Prime 3) hk
    have hc := sigmaPow_prime_sq_modEq hp he he2 hphi (by decide : Nat.Prime 7) hk
    have hd := sigmaPow_prime_modEq hp he he2 hphi hp1 hk
    have he' := sigmaPow_prime_modEq hp he he2 hphi hp2 hk
    have hmul := (((ha.mul hb).mul hc).mul hd).mul he'
    rw [Nat.dvd_iff_mod_eq_zero]
    have hfold : sigmaFacMod [(2, 2), (3, 2), (7, 2), (p1, 1), (p2, 1)] (p ^ e) (reduceK k) =
        (sigmaPrimePowMod 2 2 (p ^ e) (reduceK k) * sigmaPrimePowMod 3 2 (p ^ e) (reduceK k) *
         sigmaPrimePowMod 7 2 (p ^ e) (reduceK k) * sigmaPrimePowMod p1 1 (p ^ e) (reduceK k) *
         sigmaPrimePowMod p2 1 (p ^ e) (reduceK k)) % p ^ e := by
      simp [sigmaFacMod, Nat.mod_mul_mod]
    rw [hfold] at h0
    exact Eq.trans hmul h0
  have hd4 := hstep 2 2 (by decide) (by omega) (by omega) (by decide) h4
  have hd9 := hstep 3 2 (by decide) (by omega) (by omega) (by decide) h9
  have hd49 := hstep 7 2 (by decide) (by omega) (by omega) totient_49_dvd h49
  have hdp1 := hstep p1 1 hp1 (by omega) (by omega) (totient_pow_one_dvd hp1 hphi1) hc1
  have hdp2 := hstep p2 1 hp2 (by omega) (by omega) (totient_pow_one_dvd hp2 hphi2) hc2
  rw [pow_one] at hdp1 hdp2
  rw [hn]
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop1
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hd4 hd9) hd49) hdp1) hdp2

/-- Generic helper for 6-factor numbers `n = 2^2 * 3^2 * 7^2 * p1 * p2 * p3`. -/
private lemma dvd_six {n p1 p2 p3 : ℕ} (hn : n = 2 ^ 2 * 3 ^ 2 * 7 ^ 2 * p1 * p2 * p3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hcop1 : Nat.Coprime (2 ^ 2 * 3 ^ 2 * 7 ^ 2) p1)
    (hcop2 : Nat.Coprime (2 ^ 2 * 3 ^ 2 * 7 ^ 2 * p1) p2)
    (hcop3 : Nat.Coprime (2 ^ 2 * 3 ^ 2 * 7 ^ 2 * p1 * p2) p3)
    (hphi1 : p1 - 1 ∣ 1260) (hphi2 : p2 - 1 ∣ 1260) (hphi3 : p3 - 1 ∣ 1260)
    (h4 : ∀ r ∈ List.range 14, 1 ≤ r → sigmaFacMod [(2, 2), (3, 2), (7, 2), (p1, 1), (p2, 1), (p3, 1)] (2 ^ 2) r = 0)
    (h9 : ∀ r ∈ List.range 14, 1 ≤ r → sigmaFacMod [(2, 2), (3, 2), (7, 2), (p1, 1), (p2, 1), (p3, 1)] (3 ^ 2) r = 0)
    (h49 : ∀ r ∈ List.range 14, 1 ≤ r → sigmaFacMod [(2, 2), (3, 2), (7, 2), (p1, 1), (p2, 1), (p3, 1)] (7 ^ 2) r = 0)
    (hc1 : ∀ r ∈ List.range 14, 1 ≤ r → sigmaFacMod [(2, 2), (3, 2), (7, 2), (p1, 1), (p2, 1), (p3, 1)] (p1 ^ 1) r = 0)
    (hc2 : ∀ r ∈ List.range 14, 1 ≤ r → sigmaFacMod [(2, 2), (3, 2), (7, 2), (p1, 1), (p2, 1), (p3, 1)] (p2 ^ 1) r = 0)
    (hc3 : ∀ r ∈ List.range 14, 1 ≤ r → sigmaFacMod [(2, 2), (3, 2), (7, 2), (p1, 1), (p2, 1), (p3, 1)] (p3 ^ 1) r = 0)
    (k : ℕ) (hk : 1 ≤ k) : n ∣ sigmaPow (2 ^ k) n := by
  have hsig : sigmaPow (2 ^ k) n =
      sigmaPow (2 ^ k) (2 ^ 2) * sigmaPow (2 ^ k) (3 ^ 2) * sigmaPow (2 ^ k) (7 ^ 2) *
      sigmaPow (2 ^ k) p1 * sigmaPow (2 ^ k) p2 * sigmaPow (2 ^ k) p3 := by
    rw [hn, sigmaPow_mul hcop3, sigmaPow_mul hcop2, sigmaPow_mul hcop1,
        sigmaPow_mul (by decide : Nat.Coprime (2 ^ 2 * 3 ^ 2) (7 ^ 2)),
        sigmaPow_mul (by decide : Nat.Coprime (2 ^ 2) (3 ^ 2))]
  rw [hsig]
  have hstep : ∀ p e : ℕ, p.Prime → 1 ≤ e → e ≤ 2 → Nat.totient (p ^ e) ∣ 1260 →
      (∀ r ∈ List.range 14, 1 ≤ r → sigmaFacMod [(2, 2), (3, 2), (7, 2), (p1, 1), (p2, 1), (p3, 1)] (p ^ e) r = 0) →
      p ^ e ∣ sigmaPow (2 ^ k) (2 ^ 2) * sigmaPow (2 ^ k) (3 ^ 2) * sigmaPow (2 ^ k) (7 ^ 2) *
        sigmaPow (2 ^ k) p1 * sigmaPow (2 ^ k) p2 * sigmaPow (2 ^ k) p3 := by
    intro p e hp he he2 hphi hchk
    have hr := reduceK_bounds hk
    have h0 := hchk (reduceK k) (List.mem_range.mpr hr.2) hr.1
    have ha := sigmaPow_prime_sq_modEq hp he he2 hphi (by decide : Nat.Prime 2) hk
    have hb := sigmaPow_prime_sq_modEq hp he he2 hphi (by decide : Nat.Prime 3) hk
    have hc := sigmaPow_prime_sq_modEq hp he he2 hphi (by decide : Nat.Prime 7) hk
    have hd := sigmaPow_prime_modEq hp he he2 hphi hp1 hk
    have he' := sigmaPow_prime_modEq hp he he2 hphi hp2 hk
    have hf := sigmaPow_prime_modEq hp he he2 hphi hp3 hk
    have hmul := ((((ha.mul hb).mul hc).mul hd).mul he').mul hf
    rw [Nat.dvd_iff_mod_eq_zero]
    have hfold : sigmaFacMod [(2, 2), (3, 2), (7, 2), (p1, 1), (p2, 1), (p3, 1)] (p ^ e) (reduceK k) =
        (sigmaPrimePowMod 2 2 (p ^ e) (reduceK k) * sigmaPrimePowMod 3 2 (p ^ e) (reduceK k) *
         sigmaPrimePowMod 7 2 (p ^ e) (reduceK k) * sigmaPrimePowMod p1 1 (p ^ e) (reduceK k) *
         sigmaPrimePowMod p2 1 (p ^ e) (reduceK k) * sigmaPrimePowMod p3 1 (p ^ e) (reduceK k)) % p ^ e := by
      simp [sigmaFacMod, Nat.mod_mul_mod]
    rw [hfold] at h0
    exact Eq.trans hmul h0
  have hd4 := hstep 2 2 (by decide) (by omega) (by omega) (by decide) h4
  have hd9 := hstep 3 2 (by decide) (by omega) (by omega) (by decide) h9
  have hd49 := hstep 7 2 (by decide) (by omega) (by omega) totient_49_dvd h49
  have hdp1 := hstep p1 1 hp1 (by omega) (by omega) (totient_pow_one_dvd hp1 hphi1) hc1
  have hdp2 := hstep p2 1 hp2 (by omega) (by omega) (totient_pow_one_dvd hp2 hphi2) hc2
  have hdp3 := hstep p3 1 hp3 (by omega) (by omega) (totient_pow_one_dvd hp3 hphi3) hc3
  rw [pow_one] at hdp1 hdp2 hdp3
  rw [hn]
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop3
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop1
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide)
          (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hd4 hd9) hd49) hdp1) hdp2) hdp3

theorem solve :
    ∀ n ∈ a118076Terms, ∀ k : ℕ, 1 ≤ k → n ∣ sigmaPow (2 ^ k) n := by
  intro n hn k hk
  simp only [a118076Terms, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_dvd _
  · exact dvd_84 k hk
  · exact dvd_five (p1 := 13) (p2 := 19) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) k hk
  · exact dvd_five (p1 := 13) (p2 := 43) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) k hk
  · exact dvd_five (p1 := 19) (p2 := 43) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) k hk
  · exact dvd_five (p1 := 19) (p2 := 181) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) k hk
  · exact dvd_six (p1 := 13) (p2 := 19) (p3 := 43) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k hk
  · exact dvd_six (p1 := 13) (p2 := 19) (p3 := 181) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k hk

end OMA.A118076Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a118076.main :=
  OMA.A118076Proof.solve
