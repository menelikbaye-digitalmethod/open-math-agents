import OMAReductions.R_oeis_a108393_R1
import Mathlib

namespace GaussianSieve

theorem exists_split_prime_dvd_of_not_prime {p h : ℕ} (hp : p.Prime) (hpLarge : 500 < p)
    (hh : 0 < h) (hBound : 2 * h ^ 2 ≤ p)
    (hComposite : ¬ (p ^ 2 + 4 * h ^ 2).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ q % 4 = 1 ∧ q ∣ p ^ 2 + 4 * h ^ 2 := by
  let n := p ^ 2 + 4 * h ^ 2
  let q := n.minFac
  have hn : 0 < n := by dsimp [n]; positivity
  have hnLarge : 1 < n := by dsimp [n]; nlinarith
  have hq : q.Prime := Nat.minFac_prime hnLarge.ne'
  have hqDvd : q ∣ n := Nat.minFac_dvd n
  have hqSquare : q ^ 2 ≤ n := Nat.minFac_sq_le_self hn hComposite
  have hnBound : n < (p + 1) ^ 2 := by dsimp [n]; nlinarith
  have hqLe : q ≤ p := by
    by_contra! hqLt
    have hqStep : p + 1 ≤ q := hqLt
    have hSquare : (p + 1) ^ 2 ≤ q ^ 2 := by gcongr
    exact (hnBound.trans_le (hSquare.trans hqSquare)).false
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  have hhLt : 2 * h < p := by
    have hSq : h ≤ h ^ 2 := by nlinarith
    obtain ⟨k, hk⟩ := hpOdd
    omega
  have hpNotDvd : ¬ p ∣ 2 * h := fun hd =>
    (not_le_of_gt hhLt) (Nat.le_of_dvd (by omega) hd)
  have hnEq : n = p ^ 2 + (2 * h) ^ 2 := by dsimp [n]; ring
  have hqLt : q < p := by
    refine lt_of_le_of_ne hqLe ?_
    intro hEq
    have hd : p ∣ n := hEq ▸ hqDvd
    rw [hnEq] at hd
    have hpSquare : p ∣ p ^ 2 := by exact dvd_pow_self p (by decide)
    have hdSquare : p ∣ (2 * h) ^ 2 := by
      simpa using Nat.dvd_sub hd hpSquare
    exact hpNotDvd (hp.dvd_of_dvd_pow hdSquare)
  have hqNeTwo : q ≠ 2 := by
    intro hEq
    have hd : 2 ∣ n := hEq ▸ hqDvd
    have hEven : Even (4 * h ^ 2) := ⟨2 * h ^ 2, by ring⟩
    have hOdd : Odd n := (hpOdd.pow).add_even hEven
    exact (Nat.not_even_iff_odd.mpr hOdd) (even_iff_two_dvd.mpr hd)
  have hSquare : IsSquare (-1 : ZMod n) :=
    ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime hnEq
      (hp.coprime_iff_not_dvd.mpr hpNotDvd)
  have hqNeThree : q % 4 ≠ 3 :=
    Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
      (Nat.mem_primeFactors.mpr ⟨hq, hqDvd, hn.ne'⟩) hSquare
  have hqOdd := hq.odd_of_ne_two hqNeTwo
  obtain ⟨k, hk⟩ := hqOdd
  exact ⟨q, hq, hqLt, by omega, hqDvd⟩

end GaussianSieve

namespace GaussianSieve

/-- A factor congruent to 1 modulo 4 leaves a cofactor in the same class. -/
theorem cofactor_mod_four {p h q b : ℕ} (hp : Odd p)
    (hqb : q * b = p^2 + 4*h^2) (hq : q % 4 = 1) : b % 4 = 1 := by
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨k, hk⟩ := hp
    omega
  have hsquare : p^2 % 4 = 1 := by
    rw [pow_two, Nat.mul_mod]
    rcases hp4 with hp4 | hp4 <;> simp [hp4]
  have hmod := congrArg (fun n : ℕ => n % 4) hqb
  change (q * b) % 4 = (p^2 + 4*h^2) % 4 at hmod
  simpa [Nat.mul_mod q b 4, hq, Nat.add_mod (p^2) (4*h^2) 4, hsquare] using hmod

theorem quotient_mod_four_of_dvd {p h q : ℕ} (hp : Odd p) (hq : q % 4 = 1)
    (hdvd : q ∣ p^2 + 4*h^2) : ((p^2 + 4*h^2) / q) % 4 = 1 :=
  cofactor_mod_four hp (Nat.mul_div_cancel' hdvd) hq

/-- The factor gap of a Gaussian norm satisfying the sieve height bound. -/
theorem factor_gap_bound {p h q b : ℕ} (hp : Odd p) (hbnd : 2*h^2 ≤ p)
    (hh : 0 < h) (hqb : q*b = p^2 + 4*h^2) (hq : q < p)
    (h1 : q % 4 = 1) (h2 : b % 4 = 1) : 2*p ≤ (p-q)*((p-q)+4) := by
  have hqbZ : (q : ℤ) * b = (p : ℤ)^2 + 4*(h : ℤ)^2 := by exact_mod_cast hqb
  have hqZ : (q : ℤ) ≥ 0 := by positivity
  have hhZ : (h : ℤ) > 0 := by exact_mod_cast hh
  have hsq : (h : ℤ)^2 > 0 := by positivity
  have hsum : 2*p < q+b := by
    by_contra! hle
    have hleZ : (q : ℤ) + b ≤ 2*(p : ℤ) := by exact_mod_cast hle
    have hmul := mul_le_mul_of_nonneg_left hleZ hqZ
    nlinarith [sq_nonneg ((p : ℤ) - q)]
  have hsum4 : 2*p+4 ≤ q+b := by
    obtain ⟨k, hk⟩ := hp
    omega
  have hsumZ : 2*(p : ℤ)+4 ≤ (q : ℤ)+b := by exact_mod_cast hsum4
  have hmul := mul_le_mul_of_nonneg_left hsumZ hqZ
  have hbndZ : 2*(h : ℤ)^2 ≤ p := by exact_mod_cast hbnd
  have hgap : 2*(p : ℤ) ≤ ((p : ℤ)-q)*(((p : ℤ)-q)+4) := by nlinarith
  exact_mod_cast (show 2*(p : ℤ) ≤ ((p-q : ℕ) : ℤ)*(((p-q : ℕ) : ℤ)+4) by
    rw [Nat.cast_sub hq.le]
    exact hgap)


end GaussianSieve

namespace GaussianSieve

/-- A prime exceeding twice the height bound divides at most one norm. -/
theorem unique_hit {p q H i j : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hbig : 2*H < q) (hi : i ≤ H) (hj : j ≤ H)
    (hdi : q ∣ p^2+4*i^2) (hdj : q ∣ p^2+4*j^2) : i = j := by
  let : Fact q.Prime := ⟨hq⟩
  have hqgt : 4 < q := by
    have := hq.two_le
    omega
  have h4 : (4 : ZMod q) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 4 q).mp hz
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hqgt) hd
  have hiz := (ZMod.natCast_eq_zero_iff (p^2+4*i^2) q).mpr hdi
  have hjz := (ZMod.natCast_eq_zero_iff (p^2+4*j^2) q).mpr hdj
  push_cast at hiz hjz
  have hz : ((i : ZMod q) - j) * ((i : ZMod q) + j) * 4 = 0 := by
    calc
      _ = ((p : ZMod q)^2 + 4*(i : ZMod q)^2) -
          ((p : ZMod q)^2 + 4*(j : ZMod q)^2) := by ring
      _ = 0 := by rw [hiz, hjz, sub_self]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right h4) with hdiff | hsum
  · have hval := congrArg ZMod.val (sub_eq_zero.mp hdiff)
    simpa only [ZMod.val_natCast_of_lt (show i < q by omega),
      ZMod.val_natCast_of_lt (show j < q by omega)] using hval
  · have hval := congrArg ZMod.val (show ((i+j : ℕ) : ZMod q) = 0 by
      rw [Nat.cast_add]
      exact hsum)
    rw [ZMod.val_natCast_of_lt (show i+j < q by omega), ZMod.val_zero] at hval
    omega

/-- Any divisor having such a prime factor removes at most one height. -/
theorem card_filter_dvd_le_one {p q H d : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hbig : 2*H < q) (hqd : q ∣ d) :
    ((Finset.Icc 1 H).filter (fun h => d ∣ p^2+4*h^2)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  obtain ⟨hi, hdi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj, hdj⟩ := Finset.mem_filter.mp hj
  exact unique_hit hq hq4 hbig (Finset.mem_Icc.mp hi).2 (Finset.mem_Icc.mp hj).2
    (hqd.trans hdi) (hqd.trans hdj)


end GaussianSieve

open scoped BigOperators

namespace GaussianSieve

private theorem card_eq_sum_indicator (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((S.filter P).card : ℤ) = ∑ h ∈ S, if P h then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

private theorem moebius_coprime_indicator (a B : ℕ) (hB : B ≠ 0) :
    (∑ d ∈ B.divisors, if d ∣ a then ArithmeticFunction.moebius d else 0) =
      if Nat.Coprime a B then 1 else 0 := by
  have hgcd : a.gcd B ∣ B := Nat.gcd_dvd_right a B
  have hgcd_ne : a.gcd B ≠ 0 := ne_zero_of_dvd_ne_zero hB hgcd
  have hfilter : B.divisors.filter (fun d => d ∣ a) = (a.gcd B).divisors := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hB, hgcd_ne, and_comm]
  rw [← Finset.sum_filter, hfilter, ← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta]
  rfl

/-- Count the elements whose value is coprime to a nonzero modulus by Möbius inversion. -/
theorem coprime_count (S : Finset ℕ) (F : ℕ → ℕ) (B : ℕ) (hB : B ≠ 0) :
    ((S.filter fun h => Nat.Coprime (F h) B).card : ℤ) =
      ∑ d ∈ B.divisors, ArithmeticFunction.moebius d * ((S.filter fun h => d ∣ F h).card : ℤ) := by
  simp_rw [card_eq_sum_indicator]
  calc
    (∑ h ∈ S, if Nat.Coprime (F h) B then (1 : ℤ) else 0) =
        ∑ h ∈ S, ∑ d ∈ B.divisors, if d ∣ F h then ArithmeticFunction.moebius d else 0 := by
      exact Finset.sum_congr rfl fun h _ => (moebius_coprime_indicator (F h) B hB).symm
    _ = ∑ d ∈ B.divisors, ∑ h ∈ S, if d ∣ F h then ArithmeticFunction.moebius d else 0 :=
      Finset.sum_comm
    _ = ∑ d ∈ B.divisors, ArithmeticFunction.moebius d *
        (∑ h ∈ S, if d ∣ F h then (1 : ℤ) else 0) := by
      simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]

end GaussianSieve

namespace GaussianSieve

/-- A large prime factor reduces the corresponding Möbius term to a test for a hit. -/
theorem sparse_count (p H : ℕ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q % 4 = 1) :
    let S := Finset.Icc 1 H
    let B := ∏ q ∈ Q, q
    let hits := fun d : ℕ => S.filter (fun h => d ∣ p ^ 2 + 4 * h ^ 2)
    ((S.filter fun h => Nat.Coprime (p ^ 2 + 4 * h ^ 2) B).card : ℤ) =
      ∑ d ∈ B.divisors, ArithmeticFunction.moebius d *
        (if ∃ q ∈ Q, 2 * H < q ∧ q ∣ d then (if (hits d).Nonempty then (1 : ℤ) else 0)
         else ((hits d).card : ℤ)) := by
  intro S B hits
  have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hQ q hq).1.ne_zero
  rw [coprime_count S (fun h => p ^ 2 + 4 * h ^ 2) B hB]
  refine Finset.sum_congr rfl fun d _ => ?_
  apply congrArg (ArithmeticFunction.moebius d * ·)
  change ((hits d).card : ℤ) = _
  split_ifs with hlarge hhit
  · obtain ⟨q, hq, hbig, hqd⟩ := hlarge
    have hbound : (hits d).card ≤ 1 :=
      card_filter_dvd_le_one (hQ q hq).1 (hQ q hq).2 hbig hqd
    have hpos := Finset.card_pos.mpr hhit
    have hcard : (hits d).card = 1 := by omega
    rw [hcard]
    rfl
  · have hcard : (hits d).card = 0 := by
      exact Nat.eq_zero_of_not_pos fun hpos => hhit (Finset.card_pos.mp hpos)
    rw [hcard]
    rfl
  · rfl

end GaussianSieve

namespace GaussianSieve

theorem prime_iff_sieved {p h : ℕ} (hp : p.Prime) (hpLarge : 500 < p)
    (hh : 0 < h) (hb : 2 * h ^ 2 ≤ p) :
    let Q := (Finset.range p).filter
      (fun q => q.Prime ∧ q % 4 = 1 ∧ 2 * p ≤ (p - q) * ((p - q) + 4))
    (p ^ 2 + 4 * h ^ 2).Prime ↔ Nat.Coprime (p ^ 2 + 4 * h ^ 2) (∏ q ∈ Q, q) := by
  dsimp only
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro hn q hq
    have hqLt := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
    have hpn : p < p ^ 2 + 4 * h ^ 2 := by
      nlinarith [Nat.mul_le_mul_left p (show 2 ≤ p by omega)]
    have hqPos : 0 < q := (Finset.mem_filter.mp hq).2.1.pos
    exact hn.coprime_iff_not_dvd.mpr fun hd =>
      (not_le_of_gt (hqLt.trans hpn)) (Nat.le_of_dvd hqPos hd)
  · intro hCoprime
    by_contra hn
    obtain ⟨q, hq, hqLt, hqMod, hdvd⟩ :=
      exists_split_prime_dvd_of_not_prime hp hpLarge hh hb hn
    have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
    have hgap := factor_gap_bound hpOdd hb hh (Nat.mul_div_cancel' hdvd) hqLt hqMod
      (quotient_mod_four_of_dvd hpOdd hqMod hdvd)
    refine (hq.coprime_iff_not_dvd.mp (hCoprime q ?_).symm) hdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqLt, hq, hqMod, hgap⟩

end GaussianSieve

namespace GaussianSieve

/-- Above the given threshold the original height is twice a positive sieve height. -/
theorem height_iff {p : ℕ} (hp : p.Prime) (hpLarge : 500 < p) :
    (∃ k : ℕ, 1 ≤ k ∧ (p^2+k^2).Prime ∧ p^2+k^2 < (p+1)^2) ↔
      (∃ h : ℕ, 0 < h ∧ 2*h^2 ≤ p ∧ (p^2+4*h^2).Prime) := by
  have hp2 : p % 2 = 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
    omega
  have hnext : (p+1)^2 = p^2+2*p+1 := by ring
  constructor
  · rintro ⟨k, hk, hprime, hlt⟩
    have hk2 : k % 2 = 0 := by
      by_contra hodd
      have hk2 : k % 2 = 1 := by omega
      have hpSquare : p^2 % 2 = 1 := by rw [pow_two, Nat.mul_mod]; simp [hp2]
      have hkSquare : k^2 % 2 = 1 := by rw [pow_two, Nat.mul_mod]; simp [hk2]
      have hmod : (p^2+k^2) % 2 = 0 := by
        rw [Nat.add_mod, hpSquare, hkSquare]
      have htwo : 2 ∣ p^2+k^2 := Nat.dvd_of_mod_eq_zero hmod
      have hnorm : 2 = p^2+k^2 := ((Nat.dvd_prime hprime).mp htwo).resolve_left (by decide)
      nlinarith
    obtain ⟨h, rfl⟩ : ∃ h : ℕ, k = 2*h := ⟨k/2, by omega⟩
    have hsquare : (2*h)^2 = 4*h^2 := by ring
    rw [hsquare] at hprime hlt
    rw [hnext] at hlt
    exact ⟨h, by omega, by omega, hprime⟩
  · rintro ⟨h, hh, hbnd, hprime⟩
    have hsquare : (2*h)^2 = 4*h^2 := by ring
    refine ⟨2*h, by omega, ?_, ?_⟩
    · simpa only [hsquare] using hprime
    · rw [hnext, hsquare]
      omega

end GaussianSieve

namespace OMA.R_oeis_a108393_R1_H2_R1

/-- Finite witnesses in the first part of the open tail. -/
def H1 : Prop := ∀ p : ℕ, 500 < p → p ≤ 10000 → p.Prime → p ≠ 811 →
    ∃ h : ℕ, 0 < h ∧ 2 * h ^ 2 ≤ p ∧ (p ^ 2 + 4 * h ^ 2).Prime

/-- Positivity of the exact sieve on the remaining interval of heights. -/
def H2 : Prop := ∀ p : ℕ, 10000 < p → p.Prime →
    let H := (p / 2).sqrt
    let S := Finset.Icc 1 H
    let Q := (Finset.range p).filter fun q =>
      q.Prime ∧ q % 4 = 1 ∧ 2*p ≤ (p-q)*((p-q)+4)
    let B := ∏ q ∈ Q, q
    let hits := fun d : ℕ => S.filter (fun h => d ∣ p ^ 2 + 4 * h ^ 2)
    0 < ∑ d ∈ B.divisors, ArithmeticFunction.moebius d *
        (if ∃ q ∈ Q, 2 * H < q ∧ q ∣ d then (if (hits d).Nonempty then (1 : ℤ) else 0)
         else ((hits d).card : ℤ))

/-- The signed sum is positive exactly when a witness exists above the finite range. -/
theorem tail_iff : H2 ↔ ∀ p : ℕ, 10000 < p → p.Prime →
    ∃ k : ℕ, 1 ≤ k ∧ (p^2+k^2).Prime ∧ p^2+k^2 < (p+1)^2 := by
  unfold H2
  refine forall_congr' fun p => forall_congr' fun hl => forall_congr' fun hp => ?_
  let H := (p / 2).sqrt
  let S := Finset.Icc 1 H
  let Q := (Finset.range p).filter fun q =>
    q.Prime ∧ q % 4 = 1 ∧ 2*p ≤ (p-q)*((p-q)+4)
  let B := ∏ q ∈ Q, q
  have hQ : ∀ q ∈ Q, q.Prime ∧ q % 4 = 1 := by
    intro q hq
    obtain ⟨_, hprime, hm, _⟩ := Finset.mem_filter.mp hq
    exact ⟨hprime, hm⟩
  have hcount := GaussianSieve.sparse_count p H Q hQ
  dsimp only at hcount ⊢
  rw [← hcount, GaussianSieve.height_iff hp (by omega)]
  have hmem (h : ℕ) : h ∈ S ↔ 0 < h ∧ 2*h^2 ≤ p := by
    change h ∈ Finset.Icc 1 (p/2).sqrt ↔ _
    rw [Finset.mem_Icc, Nat.le_sqrt']
    omega
  change (0 : ℤ) < ((S.filter fun h => Nat.Coprime (p^2+4*h^2) B).card : ℤ) ↔ _
  rw [Int.natCast_pos, Finset.card_pos]
  constructor
  · rintro ⟨h, hh⟩
    obtain ⟨hs, hc⟩ := Finset.mem_filter.mp hh
    obtain ⟨hpos, hb⟩ := (hmem h).mp hs
    exact ⟨h, hpos, hb, (GaussianSieve.prime_iff_sieved hp (by omega) hpos hb).mpr hc⟩
  · rintro ⟨h, hpos, hb, hprime⟩
    exact ⟨h, Finset.mem_filter.mpr ⟨(hmem h).mpr ⟨hpos, hb⟩,
      (GaussianSieve.prime_iff_sieved hp (by omega) hpos hb).mp hprime⟩⟩

theorem main : H1 → H2 → OMA.R_oeis_a108393_R1.H2 := by
  intro hf ht p hl hp he
  by_cases hle : p ≤ 10000
  · have hne : p ≠ 811 := by
      intro e
      subst p
      exact he (by decide)
    exact (GaussianSieve.height_iff hp hl).mpr (hf p hl hle hp hne)
  · exact tail_iff.mp ht p (by omega) hp

end OMA.R_oeis_a108393_R1_H2_R1
