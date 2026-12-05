import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1
import Mathlib.NumberTheory.Multiplicity

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3
-- Credit: @AlfredMelson
-- uses note #203440

/-!
Write a = v₂(n). A step from b to b*p is allowed if b is positive and even
and p is an odd prime congruent to 2 modulo 3 dividing 2^b+1. The old seed
divides the new one. By lifting the exponent, the quotient has valuation one
at p, and no other old prime factor divides it. The quotient is 1 modulo 3,
so removing p leaves a number that is 2 modulo 3. It has a new prime divisor
in this residue class. Thus each step strictly increases the number of such
prime factors of the seed. All of them are repeated primes of a 3-free
unitary perfect number when its binary exponent is a.

H1 bounds only those odd-quotient divisors d of a that admit no step down.
H2 bounds the number of 2-mod-3 prime divisors of the single integer 2^a+1.
Both estimates are necessary if a is bounded. Together they suffice because
each step up from b reaches at most b*(2^b+1), and the number of steps is
at most the number of prime factors counted in H2. For example, starting
at b=8 the prime 257 permits arbitrarily many successive steps before any
unitary-perfect-number condition is imposed.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem quotient_valuation {p q x : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hqx : q ∣ x + 1) (hpodd : Odd p) :
    padicValNat q ((x^p+1)/(x+1)) = padicValNat q p := by
  let : Fact q.Prime := ⟨hq⟩
  have hd : x + 1 ∣ x^p + 1 := by simpa using hpodd.nat_add_dvd_pow_add_pow x 1
  have hqx' : ¬ q ∣ x := by
    intro h
    have : q ∣ 1 := (Nat.dvd_add_right h).mp hqx
    exact hq.not_dvd_one this
  rw [padicValNat.div_of_dvd hd]
  have hl := padicValNat.pow_add_pow (hq.odd_of_ne_two hq2) hqx hqx' hpodd
  simp only [one_pow] at hl
  omega

theorem fresh_prime {x p : ℕ} (hx3 : x % 3 = 1) (hx2 : 2 ∣ x)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2) (hpx : p ∣ x+1) :
    ∃ q, q.Prime ∧ q % 3 = 2 ∧ q ≠ 2 ∧ ¬q ∣ x+1 ∧ q ∣ x^p+1 := by
  let : Fact p.Prime := ⟨hp⟩
  let Q := (x^p+1)/(x+1)
  have hpodd := hp.odd_of_ne_two hp2
  have hd : x+1 ∣ x^p+1 := by simpa using hpodd.nat_add_dvd_pow_add_pow x 1
  have he : Q * (x+1) = x^p+1 := Nat.div_mul_cancel hd
  have hQ : Q ≠ 0 := by intro h; rw [h,zero_mul] at he; omega
  have hval : padicValNat p Q = 1 := by
    rw [quotient_valuation hp hp2 hpx hpodd, padicValNat_self]
  have hdp : p ∣ Q := dvd_of_one_le_padicValNat (by omega)
  let R := Q / p
  have hR : R * p = Q := Nat.div_mul_cancel hdp
  have hR0 : R ≠ 0 := by intro h; rw [h,zero_mul] at hR; exact hQ hR.symm
  have hpR : ¬ p ∣ R := by
    apply mt (dvd_iff_padicValNat_ne_zero hR0).mp
    simp [R,padicValNat.div hdp,hval]
  have hxpow : x^p % 3 = 1 := by
    have h : x ≡ 1 [MOD 3] := hx3
    simpa [Nat.ModEq] using h.pow p
  have hQ3 : Q % 3 = 1 := by
    have h := congrArg (fun t : ℕ => t % 3) he
    change (Q * (x+1)) % 3 = (x^p+1) % 3 at h
    rw [Nat.mul_mod, Nat.add_mod, hx3, Nat.add_mod (x^p), hxpow] at h
    change (Q % 3 * 2) % 3 = 2 at h
    omega
  have hR3 : R % 3 = 2 := by
    have h := congrArg (fun t : ℕ => t % 3) hR
    change (R*p)%3 = Q%3 at h
    rw [Nat.mul_mod, hp3, hQ3] at h
    omega
  obtain ⟨q,hq,hqR,hq3⟩ := exists_prime_mod3 R hR3
  have hqQ : q ∣ Q := hqR.trans (hR ▸ dvd_mul_right R p)
  have hqBig : q ∣ x^p+1 := hqQ.trans (he ▸ dvd_mul_right Q (x+1))
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2 := dvd_pow hx2 hp.ne_zero
    exact (by omega : ¬2 ∣ x^p+1) hqBig
  refine ⟨q,hq,hq3,hq2,?_,hqBig⟩
  intro hqx
  let : Fact q.Prime := ⟨hq⟩
  have hqp : q ≠ p := by rintro rfl; exact hpR hqR
  have hv := quotient_valuation hq hq2 hqx hpodd
  have hn : ¬ q ∣ p := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  change padicValNat q Q = _ at hv
  rw [padicValNat.eq_zero_of_not_dvd hn] at hv
  exact ((dvd_iff_padicValNat_ne_zero hQ).mp hqQ) hv
theorem many_prime_divisors {x p : ℕ} (hx3 : x % 3 = 1) (hx2 : 2 ∣ x)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2) (hpx : p ∣ x+1) (j : ℕ) :
    ∃ A : Finset ℕ, A.card = j+1 ∧
      ∀ q ∈ A, q.Prime ∧ q % 3 = 2 ∧ q ≠ 2 ∧ q ∣ x^(p^j)+1 := by
  induction j with
  | zero =>
    refine ⟨{p}, by simp, ?_⟩
    intro q hq
    obtain rfl : q = p := Finset.mem_singleton.mp hq
    exact ⟨hp,hp3,hp2,by simpa using hpx⟩
  | succ j ih =>
    obtain ⟨A,hA,ha⟩ := ih
    let X := x^(p^j)
    have hpodd := hp.odd_of_ne_two hp2
    have hD : x+1 ∣ X+1 := by simpa [X] using (hpodd.pow (n := j)).nat_add_dvd_pow_add_pow x 1
    have hX3 : X % 3 = 1 := by
      have hm : x ≡ 1 [MOD 3] := hx3
      simpa [Nat.ModEq,X] using hm.pow (p^j)
    have hX2 : 2 ∣ X := dvd_pow hx2 (pow_ne_zero _ hp.ne_zero)
    obtain ⟨q,hq,hq3,hq2,hnew,hqbig⟩ := fresh_prime hX3 hX2 hp hp2 hp3 (hpx.trans hD)
    have hnot : q ∉ A := fun h => hnew (ha q h).2.2.2
    have hstep : X+1 ∣ X^p+1 := by simpa using hpodd.nat_add_dvd_pow_add_pow X 1
    refine ⟨insert q A, by rw [Finset.card_insert_of_notMem hnot,hA], ?_⟩
    intro r hr
    rw [pow_succ p j,pow_mul]
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨hq,hq3,hq2,hqbig⟩
    · exact ⟨(ha r hr).1,(ha r hr).2.1,(ha r hr).2.2.1,((ha r hr).2.2.2).trans hstep⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (branch_none cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src fact2_eq)

theorem tower_forces_repeats {n : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (h3 : ¬3 ∣ n)
    {b p j m : ℕ} (hbe : Even b) (hb : b ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) (hpd : p ∣ 2^b+1) (hm : Odd m)
    (ha : padicValNat 2 n = b*p^j*m) : j+1 ≤ S.card := by
  have h3base : 2^b % 3 = 1 := by
    obtain ⟨d,hd⟩ := hbe
    rw [show b = 2*d by omega, pow_mul]
    have hc : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
    simpa [Nat.ModEq] using hc.pow d
  obtain ⟨A,hA,hf⟩ := many_prime_divisors h3base (dvd_pow (dvd_refl 2) hb) hp hp2 hp3 hpd j
  have htwopf := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hu, hu.2.ne'⟩
  have he := branch_none hu hS h3
  have hsub : A ⊆ S := by
    intro q hq
    obtain ⟨hqP,hqm,hq2,hqd⟩ := hf q hq
    have hseed : q ∣ 1 + 2^padicValNat 2 n := by
      rw [ha,pow_mul,pow_mul,add_comm]
      exact hqd.trans (by simpa using hm.nat_add_dvd_pow_add_pow ((2^b)^(p^j)) 1)
    have hsrc := dvd_two_mul_of_src hu htwopf (by simpa only [fact2_eq] using hseed)
    have hqn := dvd_of_dvd_two_mul (cop2 hqP hq2) hsrc
    have hpf := Nat.mem_primeFactors.mpr ⟨hqP,hqn,hu.2.ne'⟩
    have hEven := he.2.2.2.1 q hpf hqm
    have hpos := hqP.factorization_pos_of_dvd hu.2.ne' hqn
    exact (hS q).mpr ⟨hqP,hq2,(hqP.pow_dvd_iff_le_factorization hu.2.ne').mpr (by omega)⟩
  exact hA ▸ Finset.card_le_card hsub

theorem seed_count_increases {b p : ℕ} (hb : b ≠ 0) (he : Even b)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2) (hd : p ∣ 2^b+1) :
    ((2^b+1).primeFactors.filter (fun q => q%3=2)).card <
      ((2^(b*p)+1).primeFactors.filter (fun q => q%3=2)).card := by
  have h3 : 2^b % 3 = 1 := by
    obtain ⟨d,hd'⟩ := he
    rw [show b = 2*d by omega,pow_mul]
    have h : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
    simpa [Nat.ModEq] using h.pow d
  obtain ⟨q,hq,hqm,_,hnew,hqBig⟩ :=
    fresh_prime h3 (dvd_pow (dvd_refl 2) hb) hp hp2 hp3 hd
  rw [pow_mul]
  let A := (2^b+1).primeFactors.filter (fun r => r%3=2)
  let B := ((2^b)^p+1).primeFactors.filter (fun r => r%3=2)
  have hstep : 2^b+1 ∣ (2^b)^p+1 := by
    simpa using (hp.odd_of_ne_two hp2).nat_add_dvd_pow_add_pow (2^b) 1
  have hsub : A ⊆ B := by
    intro r hr
    obtain ⟨hmem,hm⟩ := Finset.mem_filter.mp hr
    obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hmem
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hprime,hdiv.trans hstep,by positivity⟩,hm⟩
  have hqA : q ∉ A := fun h => hnew (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).2.1
  have hqB : q ∈ B := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hq,hqBig,by positivity⟩,hqm⟩
  have hne : A ≠ B := by
    intro h
    rw [h] at hqA
    exact hqA hqB
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)

theorem exponent_bound (C k : ℕ) : ∃ U : ℕ, ∀ a : ℕ,
    ((2^a+1).primeFactors.filter (fun q => q%3=2)).card ≤ k →
    (∀ d m : ℕ, Odd m → a = d*m →
      (¬∃ b p : ℕ, b ≠ 0 ∧ Even b ∧ p.Prime ∧ p ≠ 2 ∧ p%3=2 ∧
        p ∣ 2^b+1 ∧ d=b*p) → d ≤ C) →
    a ≤ U := by
  induction k with
  | zero =>
    refine ⟨C,fun a hcard hterm => ?_⟩
    apply hterm a 1 (by decide) (by simp)
    rintro ⟨b,p,hb,he,hp,hp2,hp3,hd,rfl⟩
    have := seed_count_increases hb he hp hp2 hp3 hd
    omega
  | succ k ih =>
    obtain ⟨U,hu⟩ := ih
    refine ⟨max C (U*(2^U+1)),fun a hcard hterm => ?_⟩
    by_cases h : ∃ b p : ℕ, b ≠ 0 ∧ Even b ∧ p.Prime ∧ p ≠ 2 ∧ p%3=2 ∧
        p ∣ 2^b+1 ∧ a=b*p
    · obtain ⟨b,p,hb,he,hp,hp2,hp3,hd,rfl⟩ := h
      have hlt := seed_count_increases hb he hp hp2 hp3 hd
      have hbu : b ≤ U := by
        apply hu b (by omega)
        intro d m hm heq
        apply hterm d (m*p) (hm.mul (hp.odd_of_ne_two hp2))
        rw [heq,Nat.mul_assoc]
      have hpu : p ≤ 2^U+1 := (Nat.le_of_dvd (by positivity) hd).trans
        (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hbu) 1)
      exact (Nat.mul_le_mul hbu hpu).trans (le_max_right _ _)
    · exact (hterm a 1 (by decide) (by simp) h).trans (le_max_left _ _)

/-- Upper bound for odd-quotient divisors with no admissible predecessor. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 0 → (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    ∀ d m : ℕ, Odd m → padicValNat 2 n = d*m →
      (¬∃ b p : ℕ, b ≠ 0 ∧ Even b ∧ p.Prime ∧ p ≠ 2 ∧ p%3=2 ∧
        p ∣ 2^b+1 ∧ d=b*p) → d ≤ C

/-- Uniform budget for distinct prime divisors congruent to two modulo three in the binary seed. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 0 → (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    ((2^padicValNat 2 n+1).primeFactors.filter (fun q => q%3=2)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  rintro ⟨C,hC⟩ ⟨K,hK⟩
  obtain ⟨U,hu⟩ := exponent_bound C K
  refine ⟨U,fun n hn S hs hc hw h3 he hlo hsimple hrep hex hpar hdon h8 h16 h32 => ?_⟩
  exact hu _ (hK n hn S hs hc hw h3 he hlo hsimple hrep hex hpar hdon h8 h16 h32)
    (hC n hn S hs hc hw h3 he hlo hsimple hrep hex hpar hdon h8 h16 h32)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3
