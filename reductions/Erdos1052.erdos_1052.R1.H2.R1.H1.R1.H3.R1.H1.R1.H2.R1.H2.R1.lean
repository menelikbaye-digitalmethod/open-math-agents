import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

/-!
# Case split on the even 3-exponent branch of the 3-in-S residual family

Splits `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2` (`3 ∈ S`, `e(3) = 2^t * u`
with `u` odd and `t ∈ {1, 2} ∪ [6, ∞)`) into four branches:
- `H1`: `t = 1` and `5` simple (`n.factorization 5 = 1`), ruling out every odd prime `≤ 19` from
  dividing `u` (`u = 1 ∨ 23 ≤ u`) via the parent excluded residues `{6, 10, 14, 22, 26, 34, 38}`.
- `H2`: `t = 1` and `5 ∈ S`, with `u = 1 ∨ 23 ≤ u` and forced divisors `13, 313, 601, 41` of `n`
  from `e(5) mod 4, 8, 12, 20`.
- `H3`: `t = 2` (`41 ∣ n`), ruling out `3, 5, 7 ∣ u` (`u = 1 ∨ 11 ≤ u`) via `{12, 20, 28}` and
  deriving forced divisors from `41`: `e(41)` odd forces `7 ∣ n`, `e(41) % 4 = 2` forces `29 ∈ S`
  (via `41^2 + 1 = 2 * 29^2`), and `e(41) % 8 = 4` forces `137 ∣ n ∧ 10313 ∣ n`.
- `H4`: `6 ≤ t` (`64 ∣ e(3)`), deriving `p % 384 = 257` and `257 ≤ p` for the forced prime
  `p ∣ (3^(2^t) + 1)/2`.

Every branch also receives `source_of_repeated` for every `z ∈ S`.
-/

namespace Erdos1052H1H2H2R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect
  one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul
  dvd_two_mul_of_src)

theorem factor_dvd_n {n p r d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hr : r.Prime) (hr2 : r ≠ 2)
    (hmod : n.factorization p % (2 * d) = d) (hrd : r ∣ 1 + p ^ d) : r ∣ n := by
  have hppf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩
  have h1 : r ∣ 1 + p ^ n.factorization p := hrd.trans (one_add_pow_dvd_of_odd_mul hmod)
  exact dvd_of_dvd_two_mul (cop2 hr hr2) (dvd_two_mul_of_src h hppf h1)

theorem sq_dvd_n {n p r d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hr : r.Prime) (hr2 : r ≠ 2)
    (hmod : n.factorization p % (2 * d) = d) (hrd : r ^ 2 ∣ 1 + p ^ d) : r ^ 2 ∣ n := by
  have hppf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩
  have h1 : r ^ 2 ∣ 1 + p ^ n.factorization p := hrd.trans (one_add_pow_dvd_of_odd_mul hmod)
  have hcop : Nat.Coprime (r ^ 2) 2 := (cop2 hr hr2).pow_left 2
  exact dvd_of_dvd_two_mul hcop (dvd_two_mul_of_src h hppf h1)

theorem source_of_repeated {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz2 : z ≠ 2) (hzsq : z ^ 2 ∣ n) :
    z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul h
  have hdvd : z ^ 2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    hprod.symm ▸ Dvd.dvd.mul_left hzsq 2
  rw [← Finset.mul_prod_erase _ _ h2pf] at hdvd
  by_cases hother : ∃ p ∈ n.primeFactors.erase 2, z ∣ 1 + p ^ n.factorization p
  · obtain ⟨p, hpm, hzp⟩ := hother
    have ⟨hp2, hppf⟩ := Finset.mem_erase.mp hpm
    have hpz : p ≠ z := by
      intro hpzeq
      subst hpzeq
      have hpos := fact_pos hppf
      have hzd : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
      have hz1 : p ∣ 1 := (Nat.dvd_add_right hzd).mp (by rw [add_comm]; exact hzp)
      exact hz.one_lt.ne' (Nat.dvd_one.mp hz1)
    exact Or.inr ⟨p, hppf, hp2, hpz, hzp⟩
  · left
    have hcop_rest : Nat.Coprime (z ^ 2)
        (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) := by
      refine Nat.Coprime.pow_left 2 (Nat.Coprime.prod_right fun p hpm => ?_)
      exact (hz.coprime_iff_not_dvd).mpr (fun hd => hother ⟨p, hpm, hd⟩)
    have h2src : z ^ 2 ∣ 1 + 2 ^ n.factorization 2 := hcop_rest.dvd_of_dvd_mul_right hdvd
    rw [fact2_eq, add_comm] at h2src
    exact h2src

theorem even_odd_mod {e t u d : ℕ} (hu : Odd u) (he : e = 2 ^ t * u)
    (hdpos : 0 < d) (hdu : d ∣ u) :
    e % (2 * (2 ^ t * d)) = 2 ^ t * d := by
  obtain ⟨k, hk⟩ := hdu
  have hkodd : Odd k := hu.of_dvd_nat ⟨d, by rw [mul_comm]; exact hk⟩
  obtain ⟨j, rfl⟩ := hkodd
  have h2t : 0 < 2 ^ t := by positivity
  have hpos : 0 < 2 ^ t * d := Nat.mul_pos h2t hdpos
  rw [he, hk, show 2 ^ t * (d * (2 * j + 1)) = 2 ^ t * d + 2 * (2 ^ t * d) * j by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem u_ge_23_of_t1 {u : ℕ} (hu : Odd u)
    (hforb : ∀ q ∈ ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ), ¬ q ∣ u) :
    u = 1 ∨ 23 ≤ u := by
  by_contra h
  have hu0 : u ≠ 0 := by intro h0; rw [h0] at hu; exact Nat.not_odd_zero hu
  have hlt : u < 23 := by omega
  have hne1 : u ≠ 1 := by omega
  have huodd : u % 2 = 1 := Nat.odd_iff.mp hu
  have h3 := hforb 3 (by simp)
  have h5 := hforb 5 (by simp)
  have h7 := hforb 7 (by simp)
  have h11 := hforb 11 (by simp)
  have h13 := hforb 13 (by simp)
  have h17 := hforb 17 (by simp)
  have h19 := hforb 19 (by simp)
  interval_cases u <;> omega

theorem u_ge_11_of_t2 {u : ℕ} (hu : Odd u) (h3 : ¬ 3 ∣ u) (h5 : ¬ 5 ∣ u) (h7 : ¬ 7 ∣ u) :
    u = 1 ∨ 11 ≤ u := by
  by_contra h
  have hu0 : u ≠ 0 := by intro h0; rw [h0] at hu; exact Nat.not_odd_zero hu
  have hlt : u < 11 := by omega
  have hne1 : u ≠ 1 := by omega
  have huodd : u % 2 = 1 := Nat.odd_iff.mp hu
  interval_cases u <;> omega

theorem mod_384_of_t6 {t p : ℕ} (ht : 6 ≤ t) (hp3 : p % 3 = 2) (hdvd : 2 ^ (t + 1) ∣ p - 1)
    (hp : p.Prime) : p % 384 = 257 ∧ 257 ≤ p := by
  have h128 : 128 ∣ p - 1 :=
    (show 128 ∣ 2 ^ (t + 1) from (show (128 : ℕ) = 2 ^ 7 by norm_num) ▸ pow_dvd_pow 2 (by omega)).trans hdvd
  have hp1 := hp.one_lt
  obtain ⟨k, hk⟩ := h128
  omega

end Erdos1052H1H2H2R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∃ u : ℕ, Odd u ∧ n.factorization 3 = 2 * u ∧ (u = 1 ∨ 23 ≤ u) ∧
      ∀ q ∈ ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ), ¬ q ∣ u) →
    5 ∣ n → n.factorization 5 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S → 5 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∃ u : ℕ, Odd u ∧ n.factorization 3 = 2 * u ∧ (u = 1 ∨ 23 ≤ u) ∧
      ∀ q ∈ ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ), ¬ q ∣ u) →
    (n.factorization 5 % 4 = 2 → 13 ∣ n) → (n.factorization 5 % 8 = 4 → 313 ∣ n) →
    (n.factorization 5 % 12 = 6 → 601 ∣ n) → (n.factorization 5 % 20 = 10 → 41 ∣ n) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∃ u : ℕ, Odd u ∧ n.factorization 3 = 4 * u ∧ (u = 1 ∨ 11 ≤ u) ∧
      ¬ 3 ∣ u ∧ ¬ 5 ∣ u ∧ ¬ 7 ∣ u) →
    41 ∣ n → (n.factorization 41 % 2 = 1 → 7 ∣ n) →
    (n.factorization 41 % 4 = 2 → 29 ∈ S) →
    (n.factorization 41 % 8 = 4 → 137 ∣ n ∧ 10313 ∣ n) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∃ t u p : ℕ, 6 ≤ t ∧ Odd u ∧ n.factorization 3 = 2 ^ t * u ∧ 64 ∣ n.factorization 3 ∧
      p.Prime ∧ p ∣ n ∧ p % 3 = 2 ∧ p % 384 = 257 ∧ 257 ≤ p ∧
      p ∣ (3 ^ (2 ^ t) + 1) / 2 ∧ orderOf (3 : ZMod p) = 2 ^ (t + 1) ∧
      2 ^ (t + 1) ∣ p - 1 ∧ ¬ 2 ^ (t + 2) ∣ p - 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n h S hS hc h3S hex h5 h7 hdata => ?_⟩
  have hn : n ≠ 0 := h.2.ne'
  have hsrc : ∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q := fun z hzm => by
    obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hzm
    exact Erdos1052H1H2H2R1.source_of_repeated h hzp hz2 hzsq
  obtain ⟨t, u, p, ht, hu, htu, hp, hpn, hp3, hpd, hord, hdiv, hexact, ht1, ht2⟩ := hdata
  rcases ht with rfl | rfl | ht6
  · have hp5 : p = 5 := ht1 rfl
    subst hp5
    have hforb : ∀ q ∈ ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ), ¬ q ∣ u := by
      intro q hq hqu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hex 6 (by decide) (Erdos1052H1H2H2R1.even_odd_mod (t := 1) (d := 3) hu htu (by norm_num) hqu)
      · exact hex 10 (by decide) (Erdos1052H1H2H2R1.even_odd_mod (t := 1) (d := 5) hu htu (by norm_num) hqu)
      · exact hex 14 (by decide) (Erdos1052H1H2H2R1.even_odd_mod (t := 1) (d := 7) hu htu (by norm_num) hqu)
      · exact hex 22 (by decide) (Erdos1052H1H2H2R1.even_odd_mod (t := 1) (d := 11) hu htu (by norm_num) hqu)
      · exact hex 26 (by decide) (Erdos1052H1H2H2R1.even_odd_mod (t := 1) (d := 13) hu htu (by norm_num) hqu)
      · exact hex 34 (by decide) (Erdos1052H1H2H2R1.even_odd_mod (t := 1) (d := 17) hu htu (by norm_num) hqu)
      · exact hex 38 (by decide) (Erdos1052H1H2H2R1.even_odd_mod (t := 1) (d := 19) hu htu (by norm_num) hqu)
    have hu23 := Erdos1052H1H2H2R1.u_ge_23_of_t1 hu hforb
    have huinfo : ∃ u' : ℕ, Odd u' ∧ n.factorization 3 = 2 * u' ∧ (u' = 1 ∨ 23 ≤ u') ∧
        ∀ q ∈ ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ), ¬ q ∣ u' :=
      ⟨u, hu, by simpa using htu, hu23, hforb⟩
    by_cases h5S : 5 ∈ S
    · have h5m4 : n.factorization 5 % 4 = 2 → 13 ∣ n := fun hm =>
        Erdos1052H1H2H2R1.factor_dvd_n (d := 2) h (by norm_num) hpn (by norm_num) (by decide) hm (by norm_num)
      have h5m8 : n.factorization 5 % 8 = 4 → 313 ∣ n := fun hm =>
        Erdos1052H1H2H2R1.factor_dvd_n (d := 4) h (by norm_num) hpn (by norm_num) (by decide) hm (by norm_num)
      have h5m12 : n.factorization 5 % 12 = 6 → 601 ∣ n := fun hm =>
        Erdos1052H1H2H2R1.factor_dvd_n (d := 6) h (by norm_num) hpn (by norm_num) (by decide) hm (by norm_num)
      have h5m20 : n.factorization 5 % 20 = 10 → 41 ∣ n := fun hm =>
        Erdos1052H1H2H2R1.factor_dvd_n (d := 10) h (by norm_num) hpn (by norm_num) (by decide) hm (by norm_num)
      exact (h2 n h S hS hc h3S h5S hex (h5 h5S) h7 huinfo h5m4 h5m8 h5m12 h5m20 hsrc).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · have hf5 : n.factorization 5 = 1 := by
        have h1pos := (show Nat.Prime 5 by norm_num).factorization_pos_of_dvd hn hpn
        have hlt2 : ¬ 2 ≤ n.factorization 5 := fun h2ge =>
          h5S ((hS 5).mpr ⟨by norm_num, by decide,
            ((show Nat.Prime 5 by norm_num).pow_dvd_iff_le_factorization hn).mpr h2ge⟩)
        omega
      exact (h1 n h S hS hc h3S hex h7 huinfo hpn hf5 hsrc).trans
        ((le_max_left _ _).trans (le_max_left _ _))
  · have hp41 : p = 41 := ht2 rfl
    subst hp41
    have hn3 : ¬ 3 ∣ u := fun hd =>
      hex 12 (by decide) (Erdos1052H1H2H2R1.even_odd_mod (t := 2) (d := 3) hu htu (by norm_num) hd)
    have hn5 : ¬ 5 ∣ u := fun hd =>
      hex 20 (by decide) (Erdos1052H1H2H2R1.even_odd_mod (t := 2) (d := 5) hu htu (by norm_num) hd)
    have hn7 : ¬ 7 ∣ u := fun hd =>
      hex 28 (by decide) (Erdos1052H1H2H2R1.even_odd_mod (t := 2) (d := 7) hu htu (by norm_num) hd)
    have hu11 := Erdos1052H1H2H2R1.u_ge_11_of_t2 hu hn3 hn5 hn7
    have h41_1 : n.factorization 41 % 2 = 1 → 7 ∣ n := fun hm =>
      Erdos1052H1H2H2R1.factor_dvd_n (d := 1) h (by norm_num) hpn (by norm_num) (by decide) hm (by norm_num)
    have h41_2 : n.factorization 41 % 4 = 2 → 29 ∈ S := fun hm =>
      (hS 29).mpr ⟨by norm_num, by decide,
        Erdos1052H1H2H2R1.sq_dvd_n (d := 2) h (by norm_num) hpn (by norm_num) (by decide) hm (by norm_num)⟩
    have h41_4 : n.factorization 41 % 8 = 4 → 137 ∣ n ∧ 10313 ∣ n := fun hm =>
      ⟨Erdos1052H1H2H2R1.factor_dvd_n (d := 4) h (by norm_num) hpn (by norm_num) (by decide) hm (by norm_num),
       Erdos1052H1H2H2R1.factor_dvd_n (d := 4) h (by norm_num) hpn (by norm_num) (by decide) hm (by norm_num)⟩
    exact (h3 n h S hS hc h3S hex h5 h7 ⟨u, hu, by simpa using htu, hu11, hn3, hn5, hn7⟩
      hpn h41_1 h41_2 h41_4 hsrc).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have h64 : 64 ∣ n.factorization 3 := by
      rw [htu]
      exact ((show (64 : ℕ) = 2 ^ 6 by norm_num) ▸ pow_dvd_pow 2 ht6).trans (dvd_mul_right _ _)
    obtain ⟨hp384, hp257⟩ := Erdos1052H1H2H2R1.mod_384_of_t6 ht6 hp3 hdiv hp
    exact (h4 n h S hS hc h3S hex h5 h7
      ⟨t, u, p, ht6, hu, htu, h64, hp, hpn, hp3, hp384, hp257, hpd, hord, hdiv, hexact⟩ hsrc).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
