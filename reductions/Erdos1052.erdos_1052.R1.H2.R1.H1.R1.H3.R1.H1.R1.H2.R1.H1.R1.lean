import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

/-!
# Case split on the odd 3-exponent branch of the 3-in-S residual family

Splits `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1` (`3 ∈ S`, `Odd (e(3))`)
into four branches according to the smallest prime factor of `e(3)` (`3 ∣ e(3)`, `5 ∣ e(3)`,
`7 ∣ e(3)`, or none of `3, 5, 7`). Since `e(3)` is odd, the parent excluded residues `e(3) % 2d ≠ d`
for `d ∈ {9, 15, 17, 21, 23, 25, 29, 31, 33, 35, 37, 39}` translate directly into exact
non-divisibility `¬ d ∣ e(3)`:
- `H1`: `3 ∣ e(3)` (`e(3) = 3 * u`, `u = 1 ∨ 19 ∣ u ∨ 41 ≤ u`, `7 ∣ n`, plus forced `5 ∈ S` /
  `1201 ∣ n` from `e(7)`).
- `H2`: `5 ∣ e(3)` and `¬ 3 ∣ e(3)` (`e(3) = 5 * u`, `u = 1 ∨ 11 ≤ u`, `61 ∣ n`, `e(61)%4=2 → 1861 ∣ n`).
- `H3`: `7 ∣ e(3)` and `¬ 3, 5 ∣ e(3)` (`e(3) = 7 * u`, `u = 1 ∨ 7 ≤ u`, `547 ∣ n`,
  `e(547)%4=2 → 5 ∣ n ∧ 29921 ∣ n`).
- `H4`: `¬ 3, 5, 7 ∣ e(3)` (`11 ≤ e(3)`, every prime divisor `l ∣ e(3)` satisfies
  `l = 11 ∨ l = 13 ∨ l = 19 ∨ 41 ≤ l`, plus forced divisors `67, 661, 398581, 2851, 101917` of `n`).

Every branch also receives `source_of_repeated` for every `z ∈ S`.
-/

namespace Erdos1052H1H2H1R1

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

theorem odd_div_mod {e d : ℕ} (he : Odd e) (hdpos : 0 < d) (hde : d ∣ e) :
    e % (2 * d) = d := by
  obtain ⟨k, hk⟩ := hde
  have hkodd : Odd k := he.of_dvd_nat ⟨d, by rw [mul_comm]; exact hk⟩
  obtain ⟨j, rfl⟩ := hkodd
  rw [hk, show d * (2 * j + 1) = d + 2 * d * j by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem u_cases_of_three {u : ℕ} (hu : Odd u)
    (hforb : ∀ q ∈ ({3, 5, 7, 11, 13, 17, 23, 29, 31, 37} : Finset ℕ), ¬ q ∣ u) :
    u = 1 ∨ 19 ∣ u ∨ 41 ≤ u := by
  by_contra h
  have hu0 : u ≠ 0 := by intro h0; rw [h0] at hu; exact Nat.not_odd_zero hu
  have hlt : u < 41 := by omega
  have hne1 : u ≠ 1 := by omega
  have hn19 : ¬ 19 ∣ u := fun hd => h (Or.inr (Or.inl hd))
  have huodd : u % 2 = 1 := Nat.odd_iff.mp hu
  have h3 := hforb 3 (by simp)
  have h5 := hforb 5 (by simp)
  have h7 := hforb 7 (by simp)
  have h11 := hforb 11 (by simp)
  have h13 := hforb 13 (by simp)
  have h17 := hforb 17 (by simp)
  have h23 := hforb 23 (by simp)
  have h29 := hforb 29 (by simp)
  have h31 := hforb 31 (by simp)
  have h37 := hforb 37 (by simp)
  interval_cases u <;> omega

theorem u_cases_of_five {u : ℕ} (hu : Odd u) (h3 : ¬ 3 ∣ u) (h5 : ¬ 5 ∣ u) (h7 : ¬ 7 ∣ u) :
    u = 1 ∨ 11 ≤ u := by
  by_contra h
  have hu0 : u ≠ 0 := by intro h0; rw [h0] at hu; exact Nat.not_odd_zero hu
  have hlt : u < 11 := by omega
  have hne1 : u ≠ 1 := by omega
  have huodd : u % 2 = 1 := Nat.odd_iff.mp hu
  interval_cases u <;> omega

theorem u_cases_of_seven {u : ℕ} (hu : Odd u) (h3 : ¬ 3 ∣ u) (h5 : ¬ 5 ∣ u) :
    u = 1 ∨ 7 ≤ u := by
  by_contra h
  have hu0 : u ≠ 0 := by intro h0; rw [h0] at hu; exact Nat.not_odd_zero hu
  have hlt : u < 7 := by omega
  have hne1 : u ≠ 1 := by omega
  have huodd : u % 2 = 1 := Nat.odd_iff.mp hu
  interval_cases u <;> omega

theorem prime_div_residual {e l : ℕ} (he : Odd e) (hl : l.Prime) (hle : l ∣ e)
    (hn3 : ¬ 3 ∣ e) (hn5 : ¬ 5 ∣ e) (hn7 : ¬ 7 ∣ e)
    (hn17 : ¬ 17 ∣ e) (hn23 : ¬ 23 ∣ e) (hn29 : ¬ 29 ∣ e) (hn31 : ¬ 31 ∣ e) (hn37 : ¬ 37 ∣ e) :
    l = 11 ∨ l = 13 ∨ l = 19 ∨ 41 ≤ l := by
  have hlodd : l % 2 = 1 := Nat.odd_iff.mp (he.of_dvd_nat hle)
  by_contra h
  have hlt : l < 41 := by omega
  have hne3 : l ≠ 3 := by rintro rfl; exact hn3 hle
  have hne5 : l ≠ 5 := by rintro rfl; exact hn5 hle
  have hne7 : l ≠ 7 := by rintro rfl; exact hn7 hle
  have hne17 : l ≠ 17 := by rintro rfl; exact hn17 hle
  have hne23 : l ≠ 23 := by rintro rfl; exact hn23 hle
  have hne29 : l ≠ 29 := by rintro rfl; exact hn29 hle
  have hne31 : l ≠ 31 := by rintro rfl; exact hn31 hle
  have hne37 : l ≠ 37 := by rintro rfl; exact hn37 hle
  interval_cases l <;> norm_num at hl <;> omega

theorem zmod_pow_foldl {m a : ℕ} : ∀ (bits : List Bool) (acc e : ℕ),
    (a : ZMod m) ^ e = (acc : ZMod m) →
    (a : ZMod m) ^ (bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) e) =
      ((bits.foldl (fun x b => if b then (x * x % m) * a % m else x * x % m) acc : ℕ) : ZMod m)
  | [], _, _, h => h
  | false :: bs, acc, e, h => by
    simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
    refine zmod_pow_foldl bs (acc * acc % m) (2 * e) ?_
    rw [show 2 * e = e + e by omega, pow_add, h, ZMod.natCast_mod, Nat.cast_mul]
  | true :: bs, acc, e, h => by
    simp only [List.foldl_cons, ↓reduceIte]
    refine zmod_pow_foldl bs ((acc * acc % m) * a % m) (2 * e + 1) ?_
    rw [show 2 * e + 1 = e + e + 1 by omega, pow_succ, pow_add, h]
    simp only [ZMod.natCast_mod, Nat.cast_mul]

theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := fun h' =>
  h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using h'))

theorem zmod_pow_one_bits {p a e : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * a % p else x * x % p) 1 = 1) :
    (a : ZMod p) ^ e = 1 := by
  have h := zmod_pow_foldl (m := p) (a := a) bits 1 0 (by simp)
  rw [he, hr, Nat.cast_one] at h
  exact h

theorem zmod_pow_ne_one_bits {p a e : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * a % p else x * x % p) 1 % p ≠ 1 % p) :
    (a : ZMod p) ^ e ≠ 1 := by
  have h := zmod_pow_foldl (m := p) (a := a) bits 1 0 (by simp)
  rw [he] at h
  rw [h]
  exact zmod_ne_one hr

theorem prime_398581 : Nat.Prime 398581 := by
  refine lucas_primality 398581 (2 : ZMod 398581) ?_ (fun q hq hqd => ?_)
  · exact zmod_pow_one_bits (p := 398581) (a := 2) (e := 398580)
      [true, true, false, false, false, false, true, false, true, false, false, true, true, true, true, false, true, false, false]
      (by decide) (by decide)
  · have hfac : 398581 - 1 = 2 ^ 2 * 3 * 5 * 7 * 13 * 73 := by norm_num
    rw [hfac] at hqd
    have hmem : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 ∨ q = 73 := by
      rcases hq.dvd_mul.mp hqd with h1 | h73
      · rcases hq.dvd_mul.mp h1 with h2 | h13
        · rcases hq.dvd_mul.mp h2 with h3 | h7
          · rcases hq.dvd_mul.mp h3 with h4 | h5
            · rcases hq.dvd_mul.mp h4 with h2sq | h3p
              · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2sq)
              · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3p
            · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5
          · right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h7
        · right; right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h13
      · right; right; right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h73
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_bits (p := 398581) (a := 2) (e := 199290)
        [true, true, false, false, false, false, true, false, true, false, false, true, true, true, true, false, true, false]
        (by decide) (by decide)
    · exact zmod_pow_ne_one_bits (p := 398581) (a := 2) (e := 132860)
        [true, false, false, false, false, false, false, true, true, false, true, true, true, true, true, true, false, false]
        (by decide) (by decide)
    · exact zmod_pow_ne_one_bits (p := 398581) (a := 2) (e := 79716)
        [true, false, false, true, true, false, true, true, true, false, true, true, false, false, true, false, false]
        (by decide) (by decide)
    · exact zmod_pow_ne_one_bits (p := 398581) (a := 2) (e := 56940)
        [true, true, false, true, true, true, true, false, false, true, true, false, true, true, false, false]
        (by decide) (by decide)
    · exact zmod_pow_ne_one_bits (p := 398581) (a := 2) (e := 30660)
        [true, true, true, false, true, true, true, true, true, false, false, false, true, false, false]
        (by decide) (by decide)
    · exact zmod_pow_ne_one_bits (p := 398581) (a := 2) (e := 5460)
        [true, false, true, false, true, false, true, false, true, false, true, false, false]
        (by decide) (by decide)

theorem prime_101917 : Nat.Prime 101917 := by
  refine lucas_primality 101917 (5 : ZMod 101917) ?_ (fun q hq hqd => ?_)
  · exact zmod_pow_one_bits (p := 101917) (a := 5) (e := 101916)
      [true, true, false, false, false, true, true, true, false, false, false, false, true, true, true, false, false]
      (by decide) (by decide)
  · have hfac : 101917 - 1 = 2 ^ 2 * 3 ^ 2 * 19 * 149 := by norm_num
    rw [hfac] at hqd
    have hmem : q = 2 ∨ q = 3 ∨ q = 19 ∨ q = 149 := by
      rcases hq.dvd_mul.mp hqd with h1 | h149
      · rcases hq.dvd_mul.mp h1 with h2 | h19
        · rcases hq.dvd_mul.mp h2 with h2sq | h3sq
          · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2sq)
          · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h3sq)
        · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h19
      · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h149
    rcases hmem with rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_bits (p := 101917) (a := 5) (e := 50958)
        [true, true, false, false, false, true, true, true, false, false, false, false, true, true, true, false]
        (by decide) (by decide)
    · exact zmod_pow_ne_one_bits (p := 101917) (a := 5) (e := 33972)
        [true, false, false, false, false, true, false, false, true, false, true, true, false, true, false, false]
        (by decide) (by decide)
    · exact zmod_pow_ne_one_bits (p := 101917) (a := 5) (e := 5364)
        [true, false, true, false, false, true, true, true, true, false, true, false, false]
        (by decide) (by decide)
    · exact zmod_pow_ne_one_bits (p := 101917) (a := 5) (e := 684)
        [true, false, true, false, true, false, true, true, false, false]
        (by decide) (by decide)

end Erdos1052H1H2H1R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S →
    (∀ d ∈ ({9, 15, 17, 21, 23, 25, 29, 31, 33, 35, 37, 39} : Finset ℕ), ¬ d ∣ n.factorization 3) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∃ u : ℕ, Odd u ∧ n.factorization 3 = 3 * u ∧ (u = 1 ∨ 19 ∣ u ∨ 41 ≤ u) ∧
      ∀ q ∈ ({3, 5, 7, 11, 13, 17, 23, 29, 31, 37} : Finset ℕ), ¬ q ∣ u) →
    7 ∣ n → (n.factorization 7 % 4 = 2 → 5 ∈ S) → (n.factorization 7 % 8 = 4 → 1201 ∣ n) →
    (∑ l ∈ (n.factorization 3).primeFactors, (n.factorization 3).factorization l) ≤
      ((n.primeFactors.erase 2).erase 3).card →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S →
    (∀ d ∈ ({9, 15, 17, 21, 23, 25, 29, 31, 33, 35, 37, 39} : Finset ℕ), ¬ d ∣ n.factorization 3) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    ¬ 3 ∣ n.factorization 3 →
    (∃ u : ℕ, Odd u ∧ n.factorization 3 = 5 * u ∧ (u = 1 ∨ 11 ≤ u) ∧
      ¬ 3 ∣ u ∧ ¬ 5 ∣ u ∧ ¬ 7 ∣ u) →
    61 ∣ n → (n.factorization 61 % 4 = 2 → 1861 ∣ n) →
    (∑ l ∈ (n.factorization 3).primeFactors, (n.factorization 3).factorization l) ≤
      ((n.primeFactors.erase 2).erase 3).card →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S →
    (∀ d ∈ ({9, 15, 17, 21, 23, 25, 29, 31, 33, 35, 37, 39} : Finset ℕ), ¬ d ∣ n.factorization 3) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    ¬ 3 ∣ n.factorization 3 → ¬ 5 ∣ n.factorization 3 →
    (∃ u : ℕ, Odd u ∧ n.factorization 3 = 7 * u ∧ (u = 1 ∨ 7 ≤ u) ∧ ¬ 3 ∣ u ∧ ¬ 5 ∣ u) →
    547 ∣ n → (n.factorization 547 % 4 = 2 → 5 ∣ n ∧ 29921 ∣ n) →
    (∑ l ∈ (n.factorization 3).primeFactors, (n.factorization 3).factorization l) ≤
      ((n.primeFactors.erase 2).erase 3).card →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S →
    Odd (n.factorization 3) → 11 ≤ n.factorization 3 →
    (∀ d ∈ ({9, 15, 17, 21, 23, 25, 29, 31, 33, 35, 37, 39} : Finset ℕ), ¬ d ∣ n.factorization 3) →
    (∀ l : ℕ, l.Prime → l ∣ n.factorization 3 → l = 11 ∨ l = 13 ∨ l = 19 ∨ 41 ≤ l) →
    (11 ∣ n.factorization 3 → 67 ∣ n ∧ 661 ∣ n) →
    (13 ∣ n.factorization 3 → 398581 ∣ n) →
    (19 ∣ n.factorization 3 → 2851 ∣ n ∧ 101917 ∣ n) →
    (∀ l j : ℕ, l.Prime → l ^ (j + 1) ∣ n.factorization 3 →
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∣ n ∧ p ∣ 3 ^ n.factorization 3 + 1 ∧
        orderOf (-3 : ZMod p) = l ^ (j + 1) ∧ 2 * l ^ (j + 1) ∣ p - 1) →
    (∑ l ∈ (n.factorization 3).primeFactors, (n.factorization 3).factorization l) ≤
      ((n.primeFactors.erase 2).erase 3).card →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n h S hS hc h3S hex h5 h7 heodd hlay hcnt => ?_⟩
  have hn : n ≠ 0 := h.2.ne'
  have h9 : 3 ^ 2 ∣ n := ((hS 3).mp h3S).2.2
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans h9
  have he2 : 2 ≤ n.factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization hn).mp h9
  have hsrc : ∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q := fun z hzm => by
    obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hzm
    exact Erdos1052H1H2H1R1.source_of_repeated h hzp hz2 hzsq
  have hndvd : ∀ d ∈ ({9, 15, 17, 21, 23, 25, 29, 31, 33, 35, 37, 39} : Finset ℕ),
      ¬ d ∣ n.factorization 3 := by
    intro d hd hde
    have hdpos : 0 < d := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hdmem : d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hex d hdmem (Erdos1052H1H2H1R1.odd_div_mod heodd hdpos hde)
  by_cases h3e : 3 ∣ n.factorization 3
  · obtain ⟨u, hu_eq⟩ := h3e
    have huodd : Odd u := heodd.of_dvd_nat ⟨3, by rw [mul_comm]; exact hu_eq⟩
    have hforb : ∀ q ∈ ({3, 5, 7, 11, 13, 17, 23, 29, 31, 37} : Finset ℕ), ¬ q ∣ u := by
      intro q hq hqu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hndvd 9 (by simp) (hu_eq ▸ mul_dvd_mul_left 3 hqu)
      · exact hndvd 15 (by simp) (hu_eq ▸ mul_dvd_mul_left 3 hqu)
      · exact hndvd 21 (by simp) (hu_eq ▸ mul_dvd_mul_left 3 hqu)
      · exact hndvd 33 (by simp) (hu_eq ▸ mul_dvd_mul_left 3 hqu)
      · exact hndvd 39 (by simp) (hu_eq ▸ mul_dvd_mul_left 3 hqu)
      · exact hndvd 17 (by simp) (hu_eq ▸ dvd_mul_of_dvd_right hqu 3)
      · exact hndvd 23 (by simp) (hu_eq ▸ dvd_mul_of_dvd_right hqu 3)
      · exact hndvd 29 (by simp) (hu_eq ▸ dvd_mul_of_dvd_right hqu 3)
      · exact hndvd 31 (by simp) (hu_eq ▸ dvd_mul_of_dvd_right hqu 3)
      · exact hndvd 37 (by simp) (hu_eq ▸ dvd_mul_of_dvd_right hqu 3)
    have h7n : 7 ∣ n := Erdos1052H1H2H1R1.factor_dvd_n (d := 3) h Nat.prime_three h3n
      (by norm_num) (by decide) (Erdos1052H1H2H1R1.odd_div_mod heodd (by norm_num) ⟨u, hu_eq⟩)
      (by norm_num)
    have h7m4 : n.factorization 7 % 4 = 2 → 5 ∈ S := fun hm =>
      (hS 5).mpr ⟨by norm_num, by decide,
        Erdos1052H1H2H1R1.sq_dvd_n (d := 2) h (by norm_num) h7n (by norm_num) (by decide) hm (by norm_num)⟩
    have h7m8 : n.factorization 7 % 8 = 4 → 1201 ∣ n := fun hm =>
      Erdos1052H1H2H1R1.factor_dvd_n (d := 4) h (by norm_num) h7n (by norm_num) (by decide) hm (by norm_num)
    exact (h1 n h S hS hc h3S hndvd h5 h7
      ⟨u, huodd, hu_eq, Erdos1052H1H2H1R1.u_cases_of_three huodd hforb, hforb⟩
      h7n h7m4 h7m8 hcnt hsrc).trans ((le_max_left _ _).trans (le_max_left _ _))
  · by_cases h5e : 5 ∣ n.factorization 3
    · obtain ⟨u, hu_eq⟩ := h5e
      have huodd : Odd u := heodd.of_dvd_nat ⟨5, by rw [mul_comm]; exact hu_eq⟩
      have hn3u : ¬ 3 ∣ u := fun hd => h3e (hu_eq ▸ dvd_mul_of_dvd_right hd 5)
      have hn5u : ¬ 5 ∣ u := fun hd => hndvd 25 (by simp) (hu_eq ▸ mul_dvd_mul_left 5 hd)
      have hn7u : ¬ 7 ∣ u := fun hd => hndvd 35 (by simp) (hu_eq ▸ mul_dvd_mul_left 5 hd)
      have h61n : 61 ∣ n := Erdos1052H1H2H1R1.factor_dvd_n (d := 5) h Nat.prime_three h3n
        (by norm_num) (by decide) (Erdos1052H1H2H1R1.odd_div_mod heodd (by norm_num) ⟨u, hu_eq⟩)
        (by norm_num)
      have h61m4 : n.factorization 61 % 4 = 2 → 1861 ∣ n := fun hm =>
        Erdos1052H1H2H1R1.factor_dvd_n (d := 2) h (by norm_num) h61n (by norm_num) (by decide) hm (by norm_num)
      exact (h2 n h S hS hc h3S hndvd h5 h7 h3e
        ⟨u, huodd, hu_eq, Erdos1052H1H2H1R1.u_cases_of_five huodd hn3u hn5u hn7u, hn3u, hn5u, hn7u⟩
        h61n h61m4 hcnt hsrc).trans ((le_max_right _ _).trans (le_max_left _ _))
    · by_cases h7e : 7 ∣ n.factorization 3
      · obtain ⟨u, hu_eq⟩ := h7e
        have huodd : Odd u := heodd.of_dvd_nat ⟨7, by rw [mul_comm]; exact hu_eq⟩
        have hn3u : ¬ 3 ∣ u := fun hd => h3e (hu_eq ▸ dvd_mul_of_dvd_right hd 7)
        have hn5u : ¬ 5 ∣ u := fun hd => h5e (hu_eq ▸ dvd_mul_of_dvd_right hd 7)
        have h547n : 547 ∣ n := Erdos1052H1H2H1R1.factor_dvd_n (d := 7) h Nat.prime_three h3n
          (by norm_num) (by decide) (Erdos1052H1H2H1R1.odd_div_mod heodd (by norm_num) ⟨u, hu_eq⟩)
          (by norm_num)
        have h547m4 : n.factorization 547 % 4 = 2 → 5 ∣ n ∧ 29921 ∣ n := fun hm =>
          ⟨Erdos1052H1H2H1R1.factor_dvd_n (d := 2) h (by norm_num) h547n (by norm_num) (by decide) hm (by norm_num),
           Erdos1052H1H2H1R1.factor_dvd_n (d := 2) h (by norm_num) h547n (by norm_num) (by decide) hm (by norm_num)⟩
        exact (h3 n h S hS hc h3S hndvd h5 h7 h3e h5e
          ⟨u, huodd, hu_eq, Erdos1052H1H2H1R1.u_cases_of_seven huodd hn3u hn5u, hn3u, hn5u⟩
          h547n h547m4 hcnt hsrc).trans ((le_max_left _ _).trans (le_max_right _ _))
      · have hres : ∀ l : ℕ, l.Prime → l ∣ n.factorization 3 →
            l = 11 ∨ l = 13 ∨ l = 19 ∨ 41 ≤ l := fun l hl hle =>
          Erdos1052H1H2H1R1.prime_div_residual heodd hl hle h3e h5e h7e
            (hndvd 17 (by simp)) (hndvd 23 (by simp)) (hndvd 29 (by simp))
            (hndvd 31 (by simp)) (hndvd 37 (by simp))
        have he11 : 11 ≤ n.factorization 3 := by
          obtain ⟨l, hl, hle⟩ := Nat.exists_prime_and_dvd (show n.factorization 3 ≠ 1 by omega)
          have hle_le : l ≤ n.factorization 3 := Nat.le_of_dvd (by omega) hle
          rcases hres l hl hle with rfl | rfl | rfl | h41 <;> omega
        have h11 : 11 ∣ n.factorization 3 → 67 ∣ n ∧ 661 ∣ n := fun hd =>
          ⟨Erdos1052H1H2H1R1.factor_dvd_n (d := 11) h Nat.prime_three h3n (by norm_num) (by decide)
            (Erdos1052H1H2H1R1.odd_div_mod heodd (by norm_num) hd) (by norm_num),
           Erdos1052H1H2H1R1.factor_dvd_n (d := 11) h Nat.prime_three h3n (by norm_num) (by decide)
            (Erdos1052H1H2H1R1.odd_div_mod heodd (by norm_num) hd) (by norm_num)⟩
        have h13 : 13 ∣ n.factorization 3 → 398581 ∣ n := fun hd =>
          Erdos1052H1H2H1R1.factor_dvd_n (d := 13) h Nat.prime_three h3n
            Erdos1052H1H2H1R1.prime_398581 (by decide)
            (Erdos1052H1H2H1R1.odd_div_mod heodd (by norm_num) hd) (by norm_num)
        have h19 : 19 ∣ n.factorization 3 → 2851 ∣ n ∧ 101917 ∣ n := fun hd =>
          ⟨Erdos1052H1H2H1R1.factor_dvd_n (d := 19) h Nat.prime_three h3n (by norm_num) (by decide)
            (Erdos1052H1H2H1R1.odd_div_mod heodd (by norm_num) hd) (by norm_num),
           Erdos1052H1H2H1R1.factor_dvd_n (d := 19) h Nat.prime_three h3n
            Erdos1052H1H2H1R1.prime_101917 (by decide)
            (Erdos1052H1H2H1R1.odd_div_mod heodd (by norm_num) hd) (by norm_num)⟩
        exact (h4 n h S hS hc h3S heodd he11 hndvd hres h11 h13 h19 hlay hcnt hsrc).trans
          ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
