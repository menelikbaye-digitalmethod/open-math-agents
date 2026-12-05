import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H3.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H3.R1.H1.R1.H2
-- Credit: @DanielZhangyc

/-!
# The number of repeated odd prime factors in the graph branch of Erdős 1052

If only two odd primes repeat, the endpoint with odd exponent and the seed
prime in residue class two modulo three are distinct. The seed prime divides
the endpoint plus one and is the smaller of the two. Failure of the product
bound then places the seed prime at most 5251.

For the two lower dyadic cases, the Fermat factors specified in the parent
force a third repeated prime through short divisor chains. At multiples of
128, the multiplicative order rules out every remaining small seed prime.
The two residual bounds concern exactly three, or at least four, repeated
odd primes.
-/

namespace TwoPrimeWitness

private theorem factorization_two_pow_add_one {t e : ℕ} (ht : Odd t) (he : Odd e) :
    (1 + t ^ e).factorization 2 = (t + 1).factorization 2 := by
  let k := (t + 1).factorization 2
  have ht1 : 1 ≤ t := ht.pos
  have hbase : 2 ^ k ∣ t + 1 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero t)).mpr le_rfl
  have hminus : 2 ∣ t - 1 := by
    obtain ⟨j, rfl⟩ := ht
    exact ⟨j, by omega⟩
  have hsq : 2 ^ (k + 1) ∣ t ^ 2 - 1 := by
    rw [pow_succ, ← one_pow 2, Nat.pow_two_sub_pow_two]
    simpa only [one_pow] using mul_dvd_mul hbase hminus
  have hsqCast : (t : ZMod (2 ^ (k + 1))) ^ 2 = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (t ^ 2 - 1) (2 ^ (k + 1))).mpr hsq
    rw [Nat.cast_sub (Nat.one_le_pow 2 t ht1), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h
    exact h
  have heCast : (t : ZMod (2 ^ (k + 1))) ^ e = t := by
    obtain ⟨j, rfl⟩ := he
    let x : ZMod (2 ^ (k + 1)) := t
    change x ^ (2 * j + 1) = x
    have hx : x ^ 2 = 1 := hsqCast
    calc
      x ^ (2 * j + 1) = x ^ (2 * j) * x ^ 1 := pow_add x _ _
      _ = x := by rw [pow_mul x 2 j, hx, one_pow, one_mul, pow_one]
  have hnot : ¬2 ^ (k + 1) ∣ 1 + t ^ e := by
    intro h
    have hzero := (ZMod.natCast_eq_zero_iff (1 + t ^ e) (2 ^ (k + 1))).mpr h
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, heCast] at hzero
    have hbase' : 2 ^ (k + 1) ∣ t + 1 :=
      (ZMod.natCast_eq_zero_iff (t + 1) (2 ^ (k + 1))).mp
        (by simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hzero)
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero t)).mp hbase'
    change k + 1 ≤ k at this
    omega
  have hdvd : t + 1 ∣ 1 + t ^ e := by
    simpa only [one_pow, add_comm] using he.nat_add_dvd_pow_add_pow t 1
  have hb : 1 + t ^ e ≠ 0 := by omega
  have hlo := (Nat.prime_two.pow_dvd_iff_le_factorization hb).mp (hbase.trans hdvd)
  have hhi : ¬ k + 1 ≤ (1 + t ^ e).factorization 2 := fun h =>
    hnot ((Nat.prime_two.pow_dvd_iff_le_factorization hb).mpr h)
  change k ≤ (1 + t ^ e).factorization 2 at hlo
  change (1 + t ^ e).factorization 2 = k
  omega

/-- With two repeated odd primes, the residue-two prime is unique and divides the endpoint plus one. -/
theorem two_prime_witness {n p t : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hcard : S.card = 2) (ht : t ∈ S) (hp : p ∈ S) (hp3 : p % 3 = 2)
    (htOdd : Odd (n.factorization t)) (htEven : Even ((1 + t ^ n.factorization t).factorization 2))
    (h3 : ¬3 ∣ n) (hEven : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (hClose : ∀ q ∈ n.primeFactors, 1 + q ^ n.factorization q ∣ 2 * n)
    (hSeed : ∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) :
    t % 3 = 1 ∧ t % 4 = 3 ∧ p ≤ t ∧ 4 * p ∣ t + 1 ∧
      Odd ((t + 1).factorization p) ∧ (∀ z ∈ S, z % 3 = 2 → z = p) ∧
      p ∣ 2 ^ padicValNat 2 n + 1 := by
  classical
  obtain ⟨htPrime, ht2, htSq⟩ := (hS t).mp ht
  obtain ⟨hpPrime, hp2, _⟩ := (hS p).mp hp
  have htn : t ∣ n := (dvd_pow_self t (by decide : 2 ≠ 0)).trans htSq
  have htMem := Nat.mem_primeFactors.mpr ⟨htPrime, htn, hn⟩
  have ht3 : t % 3 = 1 := by
    have hzero : t % 3 ≠ 0 := fun h => h3 ((Nat.dvd_of_mod_eq_zero h).trans htn)
    have htwo : t % 3 ≠ 2 := fun h =>
      Nat.not_even_iff_odd.mpr htOdd (Nat.even_iff.mpr (hEven t htMem h))
    omega
  have htOddBase := htPrime.odd_of_ne_two ht2
  have hval : Even ((t + 1).factorization 2) := by
    rwa [factorization_two_pow_add_one htOddBase htOdd] at htEven
  have htFour : 4 ∣ t + 1 := by
    have htwo := even_iff_two_dvd.mp htOddBase.add_one
    have hpos := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero t) htwo
    have hle : 2 ≤ (t + 1).factorization 2 := by
      rw [Nat.even_iff] at hval
      change 0 < (t + 1).factorization 2 at hpos
      omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero t)).mpr hle
  have ht4 : t % 4 = 3 := by
    have h := Nat.mod_eq_zero_of_dvd htFour
    omega
  have hunique : ∀ z ∈ S, z % 3 = 2 → z = p := by
    have hpt : p ≠ t := by omega
    have hpair : ({p, t} : Finset ℕ) = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · simp [hcard, hpt]
    intro z hz hz3
    rw [← hpair] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    omega
  have hdiv : t + 1 ∣ 2 * n := by
    have h := htOdd.nat_add_dvd_pow_add_pow t 1
    exact (by simpa only [one_pow, add_comm] using h : t + 1 ∣ 1 + t ^ n.factorization t).trans (hClose t htMem)
  have hpOddVal : Odd ((t + 1).factorization p) := by
    by_contra hOdd
    have hpEven := Nat.not_odd_iff_even.mp hOdd
    have hterm (q : ℕ) (hq : q ∈ (t + 1).primeFactors) :
        (q : ZMod 3) ^ (t + 1).factorization q = 1 := by
      obtain ⟨hqPrime, hqDiv, _⟩ := Nat.mem_primeFactors.mp hq
      have hzero : q % 3 ≠ 0 := by
        intro h
        have hz := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h).trans hqDiv)
        omega
      rcases (by omega : q % 3 = 1 ∨ q % 3 = 2) with hq1 | hq2mod
      · have hcast := (ZMod.natCast_eq_natCast_iff' q 1 3).mpr hq1
        simp only [hcast, Nat.cast_one, one_pow]
      · have hcast : (q : ZMod 3) = -1 :=
          ((ZMod.natCast_eq_natCast_iff' q 2 3).mpr hq2mod).trans (by decide)
        have hqEven : Even ((t + 1).factorization q) := by
          by_cases hq2 : q = 2
          · simpa only [hq2] using hval
          have hqn := (hqPrime.dvd_mul.mp (hqDiv.trans hdiv)).resolve_left
            (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hqPrime Nat.prime_two).mp h))
          have hqMem := Nat.mem_primeFactors.mpr ⟨hqPrime, hqn, hn⟩
          have hqPos := hqPrime.factorization_pos_of_dvd hn hqn
          have hqSq := (hqPrime.pow_dvd_iff_le_factorization hn).mpr
            (by have h := hEven q hqMem hq2mod; omega : 2 ≤ n.factorization q)
          have heq := hunique q ((hS q).mpr ⟨hqPrime, hq2, hqSq⟩) hq2mod
          simpa only [heq] using hpEven
        rw [hcast, hqEven.neg_one_pow]
    have hcast : ((t + 1 : ℕ) : ZMod 3) =
        ∏ q ∈ (t + 1).primeFactors, (q : ZMod 3) ^ (t + 1).factorization q := by
      simpa only [Nat.cast_prod, Nat.cast_pow] using
        congrArg (fun a : ℕ => (a : ZMod 3)) (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero t))
    rw [Finset.prod_eq_one hterm, ← ZMod.natCast_mod (t + 1) 3, show (t + 1) % 3 = 2 by omega] at hcast
    exact (by decide : (2 : ZMod 3) ≠ 1) hcast
  have hpDiv := Nat.dvd_of_factorization_pos hpOddVal.pos.ne'
  have hcoprime : p.Coprime 4 := hpPrime.coprime_iff_not_dvd.mpr (by
    rw [show 4 = 2 ^ 2 by decide]
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpPrime Nat.prime_two).mp (hpPrime.dvd_of_dvd_pow h)))
  have hpFour : 4 * p ∣ t + 1 := hcoprime.symm.mul_dvd_of_dvd_of_dvd htFour hpDiv
  have hpLe : p ≤ t := by
    have hlt := Nat.le_of_dvd (Nat.succ_pos t) hpFour
    have hpPos := hpPrime.pos
    omega
  obtain ⟨z, hz, hz3, hzDiv⟩ := hSeed
  rw [hunique z hz hz3] at hzDiv
  exact ⟨ht3, ht4, hpLe, hpFour, hpOddVal, hunique, hzDiv⟩


end TwoPrimeWitness

namespace FermatChains

private theorem transfer_of_not_mem {n x y : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hF : ∀ q ∈ n.primeFactors, 1 + q ^ n.factorization q ∣ 2 * n)
    (hx : x.Prime) (hx2 : x ≠ 2) (hxn : x ∣ n) (hxS : x ∉ S)
    (hy : y.Prime) (hy2 : ¬ y ∣ 2) (hyx : y ∣ 1 + x) : y ∣ n := by
  have hepos := hx.factorization_pos_of_dvd hn hxn
  have hnotsq : ¬ x ^ 2 ∣ n := fun h => hxS ((hS x).2 ⟨hx, hx2, h⟩)
  rw [hx.pow_dvd_iff_le_factorization hn] at hnotsq
  have he : n.factorization x = 1 := by omega
  have hf := hF x (Nat.mem_primeFactors.mpr ⟨hx, hxn, hn⟩)
  rw [he, pow_one] at hf
  exact (hy.dvd_mul.mp (hyx.trans hf)).resolve_left hy2

private theorem chain {n x y : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hF : ∀ q ∈ n.primeFactors, 1 + q ^ n.factorization q ∣ 2 * n)
    (hpar : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (hx : x.Prime) (hx2 : x ≠ 2) (hxn : x ∣ n)
    (hy : y.Prime) (hy2 : ¬ y ∣ 2) (hyx : y ∣ 1 + x) (h5y : 5 ∣ 1 + y) :
    x ∈ S ∨ y ∈ S ∨ 5 ∈ S := by
  by_cases hxS : x ∈ S
  · exact Or.inl hxS
  by_cases hyS : y ∈ S
  · exact Or.inr (Or.inl hyS)
  have hyn := transfer_of_not_mem hn hS hF hx hx2 hxn hxS hy hy2 hyx
  have h5 : Nat.Prime 5 := by norm_num
  have h5n := transfer_of_not_mem hn hS hF hy (fun h => hy2 (by rw [h])) hyn hyS
    h5 (by decide) h5y
  have hpos := h5.factorization_pos_of_dvd hn h5n
  have hmod := hpar 5 (Nat.mem_primeFactors.mpr ⟨h5, h5n, hn⟩) (by decide)
  exact Or.inr (Or.inr ((hS 5).2 ⟨h5, by decide, (h5.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩))

private theorem card_three {S : Finset ℕ} {z t u : ℕ} (hz : z ∈ S) (ht : t ∈ S) (hu : u ∈ S)
    (hzt : z ≠ t) (hzu : z ≠ u) (htu : t ≠ u) : 3 ≤ S.card := by
  have hsub : ({z, t, u} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  simpa [hzt, hzu, htu] using Finset.card_le_card hsub

theorem branch32 {n t : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hF : ∀ q ∈ n.primeFactors, 1 + q ^ n.factorization q ∣ 2 * n)
    (hpar : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (ht : t ∈ S) (ht4 : t % 4 = 3) (hz : 641 ∈ S) (hxn : 6700417 ∣ n) : 3 ≤ S.card := by
  have h := chain (x := 6700417) (y := 3350209) hn hS hF hpar (by norm_num) (by decide) hxn
    (by norm_num) (by decide) (by decide) (by decide)
  rcases h with h | h | h <;> exact card_three hz ht h (by omega) (by decide) (by omega)

theorem branch64 {n t : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hF : ∀ q ∈ n.primeFactors, 1 + q ^ n.factorization q ∣ 2 * n)
    (hpar : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (ht : t ∈ S) (ht4 : t % 4 = 3) (hz : 67280421310721 ∈ S) (hxn : 274177 ∣ n) : 3 ≤ S.card := by
  have h := chain (x := 274177) (y := 137089) hn hS hF hpar (by norm_num) (by decide) hxn
    (by norm_num) (by decide) (by decide) (by decide)
  rcases h with h | h | h <;> exact card_three hz ht h (by omega) (by decide) (by omega)

end FermatChains

namespace DeepLayer

/-- An odd order for `2^128` precludes the value `-1` at every multiple of 128. -/
private theorem odd_period {p a d : ℕ} (hlarge : 2 < p)
    (ha : 128 ∣ a) (hd : Odd d) (hperiod : (2 : ZMod p) ^ (128*d) = 1) :
    ¬ p ∣ 2^a+1 := by
  intro h
  obtain ⟨k, rfl⟩ := ha
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  have hneg := eq_neg_of_add_eq_zero_left hz
  have he : ((2 : ZMod p) ^ (128*k)) ^ d = 1 := by
    rw [← pow_mul, show 128*k*d = 128*d*k by ring, pow_mul, hperiod, one_pow]
  rw [hneg, hd.neg_one_pow] at he
  have hz2 : (2 : ZMod p) = 0 := by linear_combination -he
  have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz2)
  exact (not_le_of_gt hlarge) (Nat.le_of_dvd (by decide) hdiv)

theorem no_small_seed_prime {a p : ℕ} (ha : 128 ∣ a) (hp : p.Prime)
    (hp3 : p % 3 = 2) (hodd : p ≠ 2) (hbound : p ≤ 5251) : ¬ p ∣ 2^a+1 := by
  intro h
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := ha
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  let x := (2 : ZMod p)^k
  have hx : x^128 = -1 := by
    dsimp [x]; rw [← pow_mul, Nat.mul_comm k, ← hk]; exact eq_neg_of_add_eq_zero_left hz
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro ht
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using ht)
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have hneg : (-1 : ZMod p) ≠ 1 := fun h => htwo (by linear_combination -h)
  have hord : orderOf x = 256 := orderOf_eq_prime_pow (p := 2) (n := 7)
    (by change x^128 ≠ 1; rwa [hx])
    (by change x^256 = 1; rw [show 256 = 128 * 2 by decide, pow_mul, hx]; norm_num)
  have hdvd : 256 ∣ p-1 := hord ▸ ZMod.orderOf_dvd_card_sub_one (pow_ne_zero k htwo)
  have hpos := hp.two_le
  obtain ⟨j, hj⟩ := hdvd
  have candidates : p=257 ∨ p=1025 ∨ p=1793 ∨ p=2561 ∨ p=3329 ∨ p=4097 ∨ p=4865 := by omega
  rcases candidates with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact odd_period (by decide) ⟨k, hk⟩ (show Odd 1 by decide) (by decide +kernel) h
  · exact (by norm_num : ¬ Nat.Prime 1025) hp
  · exact (by norm_num : ¬ Nat.Prime 1793) hp
  · exact (by norm_num : ¬ Nat.Prime 2561) hp
  · exact odd_period (by decide) ⟨k, hk⟩ (show Odd 13 by decide) (by decide +kernel) h
  · exact (by norm_num : ¬ Nat.Prime 4097) hp
  · exact (by norm_num : ¬ Nat.Prime 4865) hp

end DeepLayer

/-- In the two-element case, failure of the size and product bounds forces a small element. -/
theorem smallRepeatedPrime_two (S : Finset ℕ) (hcard : S.card = 2) :
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤
        (2101 : ℚ) / 2097) →
      ∃ z ∈ S, z ≤ 5251 := by
  intro hbad
  by_contra hno
  have hzlarge : ∀ z ∈ S, 5252 ≤ z := by
    intro z hz
    by_contra h
    have hzle : z ≤ 5251 := by omega
    exact hno ⟨z, hz, hzle⟩
  apply hbad
  constructor
  · intro z hz
    constructor
    · have := hzlarge z hz
      omega
    · rw [hcard]
      exact le_trans (by norm_num : 5 ≤ 5252) (hzlarge z hz)
  · have hden (z : ℕ) (hz : z ∈ S) :
        (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by
      have hzq : (5252 : ℚ) ≤ z := by exact_mod_cast hzlarge z hz
      rw [hcard]
      norm_num
      nlinarith
    have hfactor (z : ℕ) (hz : z ∈ S) :
        ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ (2101 : ℚ) / 2099 := by
      have hzq : (5252 : ℚ) ≤ z := by exact_mod_cast hzlarge z hz
      have hden' : (0 : ℚ) < (z : ℚ) - 2 - 2 := by
        simpa [hcard] using hden z hz
      rw [hcard]
      apply (div_le_div_iff₀ hden' (by norm_num : (0 : ℚ) < 2099)).2
      nlinarith
    calc
      (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤
          ∏ z ∈ S, (2101 : ℚ) / 2099 := by
        apply Finset.prod_le_prod
        · intro z hz
          exact div_nonneg (by positivity) (le_of_lt (hden z hz))
        · exact hfactor
      _ = ((2101 : ℚ) / 2099) ^ 2 := by simp [hcard, div_pow]
      _ ≤ (2101 : ℚ) / 2097 := by norm_num

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1

open scoped Classical

/-- The endpoint, seed, and two Fermat branches rule out a set of two repeated odd primes. -/
theorem three_le_card {n t : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) (hcard : 2 ≤ S.card)
    (hbad : ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097))
    (h3 : ¬ 3 ∣ n) (hpar : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (hseed : ∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1)
    (h32 : 32 ∣ padicValNat 2 n)
    (h641 : padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n)
    (hlarge : padicValNat 2 n % 128 = 64 → 67280421310721 ∈ S ∧ 274177 ∣ n)
    (ht : t ∈ S) (htOdd : Odd (n.factorization t))
    (htEven : Even ((1 + t ^ n.factorization t).factorization 2)) : 3 ≤ S.card := by
  by_contra! hlt
  have htwo : S.card = 2 := by omega
  have hn0 : n ≠ 0 := hn.2.ne'
  have hF (q : ℕ) (hq : q ∈ n.primeFactors) : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hq
  obtain ⟨p, hp, hp3, hpSeed⟩ := hseed
  obtain ⟨ht3, ht4, hpt, _, _, _, _⟩ := TwoPrimeWitness.two_prime_witness hn0 hS htwo ht hp hp3
    htOdd htEven h3 hpar hF ⟨p, hp, hp3, hpSeed⟩
  by_cases h32mod : padicValNat 2 n % 64 = 32
  · obtain ⟨hz, hx⟩ := h641 h32mod
    exact (not_le_of_gt hlt) (FermatChains.branch32 hn0 hS hF hpar ht ht4 hz hx)
  by_cases h64mod : padicValNat 2 n % 128 = 64
  · obtain ⟨hz, hx⟩ := hlarge h64mod
    exact (not_le_of_gt hlt) (FermatChains.branch64 hn0 hS hF hpar ht ht4 hz hx)
  have h128 : 128 ∣ padicValNat 2 n := by omega
  obtain ⟨z, hz, hzBound⟩ := smallRepeatedPrime_two S htwo hbad
  have hne : p ≠ t := by omega
  have hpair : ({p, t} : Finset ℕ) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · simp [htwo, hne]
  rw [← hpair] at hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  have hpBound : p ≤ 5251 := by omega
  obtain ⟨hpPrime, hp2, _⟩ := (hS p).mp hp
  exact DeepLayer.no_small_seed_prime h128 hpPrime hp3 hp2 hpBound hpSeed

/-- Bound the binary exponent when exactly three odd prime factors repeat. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card = 3 →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 128 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    32 ∣ padicValNat 2 n →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 67280421310721 ∈ S ∧ 274177 ∣ n) →
    let F := fun r : ℕ => 1+r^n.factorization r
    let E := fun r s : ℕ => r ∈ n.primeFactors ∧ s ∈ n.primeFactors ∧
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p%3=2 ∧ Odd ((F r).factorization p) ∧ Odd ((F s).factorization p)
    let L := fun r : ℕ => n.factorization r = 1 ∧ Even ((F r).factorization 2)
    let R := fun x y : ℕ => E x y ∧ ¬ L y
    let C := n.primeFactors.filter (fun x => Relation.ReflTransGen R 2 x)
    (∃ t ∈ S, t ∈ C ∧ 3 ≤ n.factorization t ∧ Odd (n.factorization t) ∧ Even ((F t).factorization 2)) →
    (∃ p ∈ S, p%3=2 ∧ p^4 ∣ n ∧ 2 ≤ (C.filter (fun x => Odd ((F x).factorization p))).card ∧
      ∃ r ∈ n.primeFactors, ∃ s ∈ n.primeFactors, L r ∧ L s ∧
        Odd ((F r).factorization p) ∧ Odd ((F s).factorization p) ∧ r + 12*p ≤ s) → padicValNat 2 n ≤ A

/-- Bound the binary exponent when at least four odd prime factors repeat. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 4 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 128 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    32 ∣ padicValNat 2 n →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 67280421310721 ∈ S ∧ 274177 ∣ n) →
    let F := fun r : ℕ => 1+r^n.factorization r
    let E := fun r s : ℕ => r ∈ n.primeFactors ∧ s ∈ n.primeFactors ∧
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p%3=2 ∧ Odd ((F r).factorization p) ∧ Odd ((F s).factorization p)
    let L := fun r : ℕ => n.factorization r = 1 ∧ Even ((F r).factorization 2)
    let R := fun x y : ℕ => E x y ∧ ¬ L y
    let C := n.primeFactors.filter (fun x => Relation.ReflTransGen R 2 x)
    (∃ t ∈ S, t ∈ C ∧ 3 ≤ n.factorization t ∧ Odd (n.factorization t) ∧ Even ((F t).factorization 2)) →
    (∃ p ∈ S, p%3=2 ∧ p^4 ∣ n ∧ 2 ≤ (C.filter (fun x => Odd ((F x).factorization p))).card ∧
      ∃ r ∈ n.primeFactors, ∃ s ∈ n.primeFactors, L r ∧ L s ∧
        Odd ((F r).factorization p) ∧ Odd ((F s).factorization p) ∧ r + 12*p ≤ s) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS hcard hbad h3 hsize hsimple hpar hseed hcount hsupply h32 h641 hlarge
  dsimp only
  intro hinside hboundary
  have hthree : 3 ≤ S.card := by
    obtain ⟨t, ht, _, _, htOdd, htEven⟩ := hinside
    exact three_le_card hn hS hcard hbad h3 hpar hseed h32 h641 hlarge ht htOdd htEven
  by_cases heq : S.card = 3
  · exact (hA n hn S hS heq hbad h3 hsize hsimple hpar hseed hcount hsupply h32 h641 hlarge
      hinside hboundary).trans (le_max_left _ _)
  · have hfour : 4 ≤ S.card := by omega
    exact (hB n hn S hS hfour hbad h3 hsize hsimple hpar hseed hcount hsupply h32 h641 hlarge
      hinside hboundary).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
