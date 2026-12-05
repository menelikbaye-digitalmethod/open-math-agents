import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1

/-!
# Three excluded repeated primes and six certified exponent divisors

This refines the nine-candidate hypothesis H2 in PR 92981. The first
step excludes three prime candidates. For the six remaining witnesses,
this file proves that the respective integers 512, 512, 2048, 16384,
2048 and 16384 divide their exponents. The second step asks for the
uniform upper bound with those restrictions available.

The earlier exponent certificates are due to KevinBigham and The HOMIES
BOARD in https://github.com/lefttosolve2/open-math-agents/pull/110002 .
Daniel Zagaynov, with OpenAI Codex, proved the casewise increases.
The complete research proof, factor sources and reproduction files are at
https://github.com/DanielZagaynov/open-math-agents/tree/0262d24f18417ef605739fdef34c0ae105e3f6df/research/Erdos1052/six-exponents/case-extensions .
-/

-- Credit: @DanielZagaynov

/-
# The exponent of each surviving repeated prime is divisible by 32 when z ≡ 2 (mod 3)

For a fixed prime w dividing a unitary-perfect n, write v for its exponent
in n. Every odd prime divisor of w^v+1 divides n. If 2^j divides v with
odd quotient, then w^(2^j)+1 divides w^v+1. For each of the six remaining
values of w we exclude j = 0, 1, 2, 3 by ruling out these four divisors.

For w = 15619 at j = 3, the odd part of w^8+1 has two coprime factors
congruent to 2 modulo 3, namely 32042753 and 55267011536897341409749457.
Each would require the unique exceptional prime z. For w = 16651 at j = 1,
the prime 2293 would have to divide n to the first power, forcing the
forbidden factor 37 of 2294. For w = 17839 at j = 0, the factor 5 would
be supplied twice, since it already divides the component 19+1.

For the additional branch assumption z ≡ 2 (mod 3), divisibility by 32 follows
by ruling out w^16+1. The case w = 16651 uses two coprime factors congruent
to 2 modulo 3. For w = 17839 and w = 18121 a forced simple prime would
force the forbidden primes 199 and 6803, respectively.

The earlier exponent bounds and their source chains are due to KevinBigham and The HOMIES BOARD in official PR 110002. Daniel Zagaynov, with OpenAI Codex, specializes them here. The source-prime and exponent-lifting
lemmas are reused from the other binary branch in official PR 133815.
-/

namespace Erdos1052SixExponents

private theorem prime_factor_two_mod_three (m : ℕ) (hm : m % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ∣ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    by_cases hr : p % 3 = 2
    · exact ⟨p,hp,hr,hd⟩
    obtain ⟨u,hu⟩ := hd
    have hmu : (p % 3 * (u % 3)) % 3 = 2 := by rwa [hu, Nat.mul_mod] at hm
    have hr1 : p % 3 = 1 := by
      by_contra hn
      have hz : p % 3 = 0 := by omega
      simp [hz] at hmu
    have hu2 : u % 3 = 2 := by simpa [hr1] using hmu
    have hlt : u < m := by
      rw [hu]
      exact lt_mul_of_one_lt_left (show 0 < u by omega) hp.one_lt
    obtain ⟨q,hq,hqr,hqd⟩ := ih u hlt hu2
    exact ⟨q,hq,hqr,hu ▸ dvd_mul_of_dvd_right hqd p⟩

private theorem force_prime {n p q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (h2 : ¬ q ∣ 2)
    (hd : q ∣ p ^ n.factorization p + 1) : q ∣ n := by
  obtain ⟨hn, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'] at hsum
  have h : 1 + p ^ n.factorization p ∣ 2*n := by
    rw [← hsum]
    exact Finset.dvd_prod_of_mem _ hp
  rw [add_comm] at hd
  exact (hq.dvd_mul.mp (hd.trans h)).resolve_left h2

private theorem lift_power {n w d q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hw : w ∈ n.primeFactors) (hq : q.Prime) (h2 : ¬ q ∣ 2)
    (hd : q ∣ w^d + 1) (hno : ¬ q ∣ n) (hm : d ∣ n.factorization w) :
    (2*d) ∣ n.factorization w := by
  obtain ⟨t,ht⟩ := hm
  by_cases he : Even t
  · obtain ⟨x,hx⟩ := he
    exact ⟨x, by rw [ht,hx]; ring⟩
  · have hodd : Odd t := by simpa using he
    have hs := hodd.nat_add_dvd_pow_add_pow (w^d) 1
    simp only [one_pow, ← pow_mul, ← ht] at hs
    exact (hno (force_prime hu hw hq h2 (hd.trans hs))).elim


set_option maxHeartbeats 1000000 in
theorem exponent_multiple {n z w : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ q, q∈({3967,z,w} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hz : 2097153≤z) (h19 : 19∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2224 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (oddEx : ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n →
      q∈({3967,z,w} : Finset ℕ))
    (hw : w∈({15391,15619,16651,17029,17839,18121} : Finset ℕ)) :
    16 ∣ n.factorization w := by
  have wmem : w∈n.primeFactors := by
    obtain ⟨hp,_,hd⟩ := (supp w).mp (by simp)
    exact Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self _ (by decide : 2≠0)).trans hd,hu.2.ne'⟩
  have largew : 15000 < w := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw; omega
  have wmod : w%3=1 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw; omega
  have nosmall (q : ℕ) (hp : q.Prime) (lt : q<2224)
      (out : q∉({2,3,5,7,19,31,223,607} : Finset ℕ)) : ¬ q∣n := by
    intro h
    exact out (by simpa only [Finset.mem_insert,Finset.mem_singleton] using small q hp h lt)
  have uniqueP (q : ℕ) (hp : q.Prime) (h2 : q≠2) (h5 : q≠5)
      (hr : q%3=2) (hd : q∣n) : q=z := by
    have h := oddEx q hp h2 h5 hr hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at h; omega
  have qsimple (q : ℕ) (hp : q.Prime) (h2 : q≠2) (hq : q∣n)
      (exc : q∉({3967,z,w}:Finset ℕ)) : n.factorization q=1 := by
    have low := hp.factorization_pos_of_dvd hu.2.ne' hq
    have high : ¬2≤n.factorization q := fun h => exc ((supp q).mpr
      ⟨hp,h2,(hp.pow_dvd_iff_le_factorization hu.2.ne').mpr h⟩)
    omega
  have no2293 : ¬2293∣n := by
    intro h
    have exp := qsimple 2293 (by norm_num1) (by decide) h
      (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)
    apply nosmall 37 (by norm_num1) (by decide) (by decide)
    apply force_prime hu (Nat.mem_primeFactors.mpr ⟨by norm_num1,h,hu.2.ne'⟩) (by norm_num1) (by decide)
    rw [exp]; decide
  have no121169 : ¬121169∣n := fun h => by
    have := uniqueP 121169 (by norm_num1) (by decide) (by decide) (by decide) h
    omega
  have noFive : ¬5∣w^n.factorization w+1 := by
    intro h
    have exp := qsimple 19 (by norm_num1) (by decide) h19
      (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)
    have h19n : 19∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num1,h19,hu.2.ne'⟩
    have sub : ({w,19}:Finset ℕ) ⊆ n.primeFactors :=
      Finset.insert_subset wmem (Finset.singleton_subset_iff.mpr h19n)
    have pair := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1+q^n.factorization q) sub
    obtain ⟨hn,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
    rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'] at bal
    rw [Finset.prod_pair (by omega),bal,exp,pow_one, Nat.add_comm 1 (w^_)] at pair
    have h5sq : 5^2∣2*n := (pow_two 5 ▸ Nat.mul_dvd_mul h (by decide : 5 ∣ 1+19)).trans pair
    have h5n : 5^2∣n := (by decide : Nat.Coprime (5^2) 2).dvd_of_dvd_mul_left h5sq
    have := (supp 5).mpr ⟨by norm_num1,by decide,h5n⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
  simp only [Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · have h2 : 2∣n.factorization 15391 := by
      exact lift_power (d:=1) hu wmem (q:=13) (by norm_num1) (by decide) (by decide +kernel) (nosmall 13 (by norm_num1) (by decide) (by decide)) (one_dvd _)
    have h4 : 4∣n.factorization 15391 := by
      exact lift_power (d:=2) hu wmem (q:=149) (by norm_num1) (by decide) (by decide +kernel) (nosmall 149 (by norm_num1) (by decide) (by decide)) h2
    have h8 : 8∣n.factorization 15391 := by
      exact lift_power (d:=4) hu wmem (q:=337) (by norm_num1) (by decide) (by decide +kernel) (nosmall 337 (by norm_num1) (by decide) (by decide)) h4
    have h16 : 16∣n.factorization 15391 := by
      exact lift_power (d:=8) hu wmem (q:=17) (by norm_num1) (by decide) (by decide +kernel) (nosmall 17 (by norm_num1) (by decide) (by decide)) h8
    exact h16
  · have h2 : 2∣n.factorization 15619 := by
      exact lift_power (d:=1) hu wmem (q:=11) (by norm_num1) (by decide) (by decide +kernel) (nosmall 11 (by norm_num1) (by decide) (by decide)) (one_dvd _)
    have h4 : 4∣n.factorization 15619 := by
      exact lift_power (d:=2) hu wmem (q:=17) (by norm_num1) (by decide) (by decide +kernel) (nosmall 17 (by norm_num1) (by decide) (by decide)) h2
    have h8 : 8∣n.factorization 15619 := by
      exact lift_power (d:=4) hu wmem (q:=593) (by norm_num1) (by decide) (by decide +kernel) (nosmall 593 (by norm_num1) (by decide) (by decide)) h4
    have h16 : 16∣n.factorization 15619 := by
      obtain ⟨t,ht⟩ := h8
      by_contra no
      have odd : Odd t := ⟨t/2,by omega⟩
      have lift := odd.nat_add_dvd_pow_add_pow (15619^8) 1
      simp only [one_pow,←pow_mul,←ht] at lift
      let c : ℕ := 55267011536897341409749457
      have cd : c∣15619^8+1 := by decide +kernel
      have pd : 32042753∣15619^8+1 := by decide +kernel
      have force (v : ℕ) (prime : v.Prime) (two : v≠2) (divides : v∣15619^8+1) : v∣n :=
        force_prime hu wmem prime (fun h => two ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)) (divides.trans lift)
      have e1 := uniqueP 32042753 (by norm_num1) (by decide) (by decide) (by decide)
        (force _ (by norm_num1) (by decide) pd)
      obtain ⟨p,pp,pr,pc⟩ := prime_factor_two_mod_three c (by decide)
      have ne2 : p≠2 := fun h => (by decide : ¬2∣c) (h ▸ pc)
      have ne5 : p≠5 := fun h => (by decide : ¬5∣c) (h ▸ pc)
      have e2 := uniqueP p pp ne2 ne5 pr (force p pp ne2 (pc.trans cd))
      have eq : p=32042753 := e2.trans e1.symm
      exact (by decide +kernel : ¬32042753∣c) (eq ▸ pc)
    exact h16
  · have h2 : 2∣n.factorization 16651 := by
      exact lift_power (d:=1) hu wmem (q:=23) (by norm_num1) (by decide) (by decide +kernel) (nosmall 23 (by norm_num1) (by decide) (by decide)) (one_dvd _)
    have h4 : 4∣n.factorization 16651 := by
      exact lift_power (d:=2) hu wmem (q:=2293) (by norm_num1) (by decide) (by decide +kernel) no2293 h2
    have h8 : 8∣n.factorization 16651 := by
      exact lift_power (d:=4) hu wmem (q:=17) (by norm_num1) (by decide) (by decide +kernel) (nosmall 17 (by norm_num1) (by decide) (by decide)) h4
    have h16 : 16∣n.factorization 16651 := by
      exact lift_power (d:=8) hu wmem (q:=113) (by norm_num1) (by decide) (by decide +kernel) (nosmall 113 (by norm_num1) (by decide) (by decide)) h8
    exact h16
  · have h2 : 2∣n.factorization 17029 := by
      exact lift_power (d:=1) hu wmem (q:=13) (by norm_num1) (by decide) (by decide +kernel) (nosmall 13 (by norm_num1) (by decide) (by decide)) (one_dvd _)
    have h4 : 4∣n.factorization 17029 := by
      exact lift_power (d:=2) hu wmem (q:=269) (by norm_num1) (by decide) (by decide +kernel) (nosmall 269 (by norm_num1) (by decide) (by decide)) h2
    have h8 : 8∣n.factorization 17029 := by
      exact lift_power (d:=4) hu wmem (q:=41) (by norm_num1) (by decide) (by decide +kernel) (nosmall 41 (by norm_num1) (by decide) (by decide)) h4
    have h16 : 16∣n.factorization 17029 := by
      exact lift_power (d:=8) hu wmem (q:=17) (by norm_num1) (by decide) (by decide +kernel) (nosmall 17 (by norm_num1) (by decide) (by decide)) h8
    exact h16
  · have h2 : 2∣n.factorization 17839 := by
      by_contra no
      have odd : Odd (n.factorization 17839) := ⟨n.factorization 17839/2,by omega⟩
      have lift := odd.nat_add_dvd_pow_add_pow 17839 1
      simp only [one_pow] at lift
      exact noFive ((by decide : 5∣17839+1).trans lift)
    have h4 : 4∣n.factorization 17839 := by
      exact lift_power (d:=2) hu wmem (q:=73) (by norm_num1) (by decide) (by decide +kernel) (nosmall 73 (by norm_num1) (by decide) (by decide)) h2
    have h8 : 8∣n.factorization 17839 := by
      exact lift_power (d:=4) hu wmem (q:=881) (by norm_num1) (by decide) (by decide +kernel) (nosmall 881 (by norm_num1) (by decide) (by decide)) h4
    have h16 : 16∣n.factorization 17839 := by
      exact lift_power (d:=8) hu wmem (q:=17) (by norm_num1) (by decide) (by decide +kernel) (nosmall 17 (by norm_num1) (by decide) (by decide)) h8
    exact h16
  · have h2 : 2∣n.factorization 18121 := by
      exact lift_power (d:=1) hu wmem (q:=13) (by norm_num1) (by decide) (by decide +kernel) (nosmall 13 (by norm_num1) (by decide) (by decide)) (one_dvd _)
    have h4 : 4∣n.factorization 18121 := by
      exact lift_power (d:=2) hu wmem (q:=137) (by norm_num1) (by decide) (by decide +kernel) (nosmall 137 (by norm_num1) (by decide) (by decide)) h2
    have h8 : 8∣n.factorization 18121 := by
      exact lift_power (d:=4) hu wmem (q:=121169) (by norm_num1) (by decide) (by decide +kernel) no121169 h4
    have h16 : 16∣n.factorization 18121 := by
      exact lift_power (d:=8) hu wmem (q:=97) (by norm_num1) (by decide) (by decide +kernel) (nosmall 97 (by norm_num1) (by decide) (by decide)) h8
    exact h16

private theorem prime_147593647 : Nat.Prime 147593647 := by
  refine lucas_primality 147593647 (6 : ZMod 147593647) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 147593647 - 1 = [2^1, 3^2, 79^1, 271^1, 383^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

private theorem prime_122207539717 : Nat.Prime 122207539717 := by
  refine lucas_primality 122207539717 (2 : ZMod 122207539717) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 122207539717 - 1 = [2^2, 3^2, 23^1, 147593647^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_147593647).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

private theorem prime_547054927227072258531947 : Nat.Prime 547054927227072258531947 := by
  refine lucas_primality 547054927227072258531947 (2 : ZMod 547054927227072258531947) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 547054927227072258531947 - 1 = [2^1, 19^1, 24107^1, 4886593^1, 122207539717^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_122207539717).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

private theorem prime_2788142024302585555724262358081 : Nat.Prime 2788142024302585555724262358081 := by
  refine lucas_primality 2788142024302585555724262358081 (14 : ZMod 2788142024302585555724262358081) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 2788142024302585555724262358081 - 1 = [2^6, 3^1, 5^1, 5309^1, 547054927227072258531947^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_547054927227072258531947).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide


private theorem exclude_pair {n w z : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (wmem : w∈n.primeFactors)
    (unique : ∀ q, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q=z)
    (h16 : 16∣n.factorization w) (a b : ℕ)
    (ha : a∣w^16+1) (hb : b∣w^16+1) (ha3 : a%3=2) (hb3 : b%3=2)
    (ha2 : ¬2∣a) (hb2 : ¬2∣b) (ha5 : ¬5∣a) (hb5 : ¬5∣b)
    (hab : a.Coprime b) : 32∣n.factorization w := by
  obtain ⟨t,ht⟩ := h16
  by_contra no
  have odd : Odd t := ⟨t/2, by omega⟩
  have lift := odd.nat_add_dvd_pow_add_pow (w^16) 1
  simp only [one_pow, ←pow_mul, ←ht] at lift
  have shared (m : ℕ) (h3 : m%3=2) (h2 : ¬2∣m) (h5 : ¬5∣m)
      (hm : m∣w^16+1) : z.Prime ∧ z∣m := by
    obtain ⟨q,hq,hr,hd⟩ := prime_factor_two_mod_three m h3
    have ne2 : q≠2 := fun he => h2 (he ▸ hd)
    have ne5 : q≠5 := fun he => h5 (he ▸ hd)
    have hq2 := fun (h : q∣2) => ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    have eq := unique q hq ne2 ne5 hr (force_prime hu wmem hq hq2 (hd.trans (hm.trans lift)))
    exact eq ▸ ⟨hq,hd⟩
  obtain ⟨hp, d1⟩ := shared a ha3 ha2 ha5 ha
  obtain ⟨_, d2⟩ := shared b hb3 hb2 hb5 hb
  exact hp.not_dvd_one (by simpa only [hab.gcd_eq_one] using Nat.dvd_gcd d1 d2)

set_option maxHeartbeats 1000000 in
theorem exponent_multiple_32 {n z w : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ q, q∈({3967,z,w} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hz : 2097153≤z) (hz3 : z%3=2) (h19 : 19∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2224 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (oddEx : ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n →
      q∈({3967,z,w} : Finset ℕ))
    (hw : w∈({15391,15619,16651,17029,17839,18121} : Finset ℕ)) :
    32 ∣ n.factorization w := by
  have h16 := exponent_multiple hu supp hz h19 small oddEx hw
  have wmem : w∈n.primeFactors := by
    obtain ⟨hp,_,hd⟩ := (supp w).mp (by simp)
    exact Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self _ (by decide : 2≠0)).trans hd,hu.2.ne'⟩
  have wrange : w<19000 ∧ w%3=1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    constructor <;> omega
  have unique (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h5 : q≠5)
      (hr : q%3=2) (hd : q∣n) : q=z := by
    have exc := oddEx q hq h2 h5 hr hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at exc
    omega
  have bounded (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h5 : q≠5)
      (hr : q%3=2) (hlt : q<2097153) : ¬q∣n := by
    intro hd
    have := unique q hq h2 h5 hr hd
    omega
  have successor (p q : ℕ) (hp : p.Prime) (hp3 : p%3=1) (large : 19000<p)
      (hq : q.Prime) (hq2 : ¬q∣2) (hd : q∣p+1) (no : ¬q∣n) : ¬p∣n := by
    intro h
    have hp1 := hp.factorization_pos_of_dvd hu.2.ne' h
    have hi : ¬2≤n.factorization p := by
      intro h2
      have exc := (supp p).mpr ⟨hp, by omega, (hp.pow_dvd_iff_le_factorization hu.2.ne').mpr h2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at exc
      omega
    have he : n.factorization p=1 := by omega
    apply no
    exact force_prime hu (Nat.mem_primeFactors.mpr ⟨hp,h,hu.2.ne'⟩) hq hq2 (by simpa [he] using hd)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lift_power (d:=16) hu wmem (q:=93281) (by norm_num1) (by decide) (by decide +kernel)
      (bounded _ (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h16
  · exact lift_power (d:=16) hu wmem (q:=193) (by norm_num1) (by decide) (by decide +kernel)
      (fun h => by have := small 193 (by norm_num1) h (by decide); omega) h16
  · exact exclude_pair hu wmem unique h16 2283551496024737 7645472447676500798172042658356093438382230007790273
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · exact lift_power (d:=16) hu wmem (q:=45569) (by norm_num1) (by decide) (by decide +kernel)
      (bounded _ (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h16
  · have no199 : ¬199∣n := fun h => by have := small 199 (by norm_num1) h (by decide); omega
    exact lift_power (d:=16) hu wmem (q:=2788142024302585555724262358081) prime_2788142024302585555724262358081
      (by decide) (by decide +kernel) (successor _ 199 prime_2788142024302585555724262358081
        (by decide) (by decide) (by norm_num1) (by decide) (by decide +kernel) no199) h16
  · have no6803 := bounded 6803 (by norm_num1) (by decide) (by decide) (by decide) (by decide)
    exact lift_power (d:=16) hu wmem (q:=2108929) (by norm_num1) (by decide) (by decide +kernel)
      (successor _ 6803 (by norm_num1) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no6803) h16

private theorem prior_exclude_pair {n w d z : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (wmem : w∈n.primeFactors)
    (unique : ∀ q, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q=z)
    (base : d∣n.factorization w) (a b : ℕ)
    (ha : a∣w^d+1) (hb : b∣w^d+1) (ha3 : a%3=2) (hb3 : b%3=2)
    (ha2 : ¬2∣a) (hb2 : ¬2∣b) (ha5 : ¬5∣a) (hb5 : ¬5∣b)
    (hab : a.Coprime b) : (2*d)∣n.factorization w := by
  obtain ⟨t,ht⟩ := base
  by_cases even : Even t
  · obtain ⟨k,hk⟩ := even
    exact ⟨k, by rw [ht,hk]; ring⟩
  exfalso
  have odd : Odd t := by simpa using even
  have lift := odd.nat_add_dvd_pow_add_pow (w^d) 1
  simp only [one_pow, ←pow_mul, ←ht] at lift
  have shared (m : ℕ) (h3 : m%3=2) (h2 : ¬2∣m) (h5 : ¬5∣m)
      (hm : m∣w^d+1) : z.Prime ∧ z∣m := by
    obtain ⟨q,hq,hr,hd⟩ := prime_factor_two_mod_three m h3
    have ne2 : q≠2 := fun he => h2 (he ▸ hd)
    have ne5 : q≠5 := fun he => h5 (he ▸ hd)
    have hq2 := fun (h : q∣2) => ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    have eq := unique q hq ne2 ne5 hr (force_prime hu wmem hq hq2 (hd.trans (hm.trans lift)))
    exact eq ▸ ⟨hq,hd⟩
  obtain ⟨hp, d1⟩ := shared a ha3 ha2 ha5 ha
  obtain ⟨_, d2⟩ := shared b hb3 hb2 hb5 hb
  exact hp.not_dvd_one (by simpa only [hab.gcd_eq_one] using Nat.dvd_gcd d1 d2)

private theorem priorPrime_3053621761 : Nat.Prime 3053621761 := by
  refine lucas_primality 3053621761 (19 : ZMod 3053621761) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 3053621761-1 = [2^9, 3^1, 5^1, 7^1, 79^1, 719^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

private theorem priorPrime_1526810881 : Nat.Prime 1526810881 := by
  refine lucas_primality 1526810881 (11 : ZMod 1526810881) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 1526810881-1 = [2^8, 3^1, 5^1, 7^1, 79^1, 719^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

private theorem priorPrime_763405441 : Nat.Prime 763405441 := by
  refine lucas_primality 763405441 (11 : ZMod 763405441) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 763405441-1 = [2^7, 3^1, 5^1, 7^1, 79^1, 719^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

private theorem priorPrime_12312991 : Nat.Prime 12312991 := by
  refine lucas_primality 12312991 (3 : ZMod 12312991) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 12312991-1 = [2^1, 3^2, 5^1, 136811^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

private theorem priorPrime_9188353 : Nat.Prime 9188353 := by
  refine lucas_primality 9188353 (5 : ZMod 9188353) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 9188353-1 = [2^10, 3^2, 997^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem prior_six {n z w : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ q, q∈({3967,z,w} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hz : 2097153≤z) (hz3 : z%3=2) (h19 : 19∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2224 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (oddEx : ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n →
      q∈({3967,z,w} : Finset ℕ))
    (hw : w∈({15391,15619,16651,17029,17839,18121} : Finset ℕ)) :
    (if w=15391 ∨ w=15619 then 256 else if w=16651 ∨ w=18121 then 512 else if w=17029 then 64 else 32) ∣ n.factorization w := by
  have base := exponent_multiple_32 hu supp hz hz3 h19 small oddEx hw
  have wmem : w∈n.primeFactors := by
    obtain ⟨hp,_,hd⟩ := (supp w).mp (by simp)
    exact Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self _ (by decide : 2≠0)).trans hd,hu.2.ne'⟩
  have wrange : w<19000 ∧ w%3=1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    constructor <;> omega
  have unique (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h5 : q≠5)
      (hr : q%3=2) (hd : q∣n) : q=z := by
    have exc := oddEx q hq h2 h5 hr hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at exc
    omega
  have bounded (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h5 : q≠5)
      (hr : q%3=2) (hlt : q<2097153) : ¬q∣n := by
    intro hd
    have := unique q hq h2 h5 hr hd
    omega
  have successor (p q : ℕ) (hp : p.Prime) (hp3 : p%3=1) (neq : p≠w) (diff : p≠3967)
      (hq : q.Prime) (hq2 : ¬q∣2) (hd : q∣p+1) (no : ¬q∣n) : ¬p∣n := by
    intro h
    have hp1 := hp.factorization_pos_of_dvd hu.2.ne' h
    have hi : ¬2≤n.factorization p := by
      intro h2
      have exc := (supp p).mpr ⟨hp, by omega, (hp.pow_dvd_iff_le_factorization hu.2.ne').mpr h2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at exc
      omega
    have he : n.factorization p=1 := by omega
    apply no
    exact force_prime hu (Nat.mem_primeFactors.mpr ⟨hp,h,hu.2.ne'⟩) hq hq2 (by simpa [he] using hd)

  have forbidden (p : ℕ) (hp : p.Prime) (lt : p<2224)
      (out : p∉({2,3,5,7,19,31,223,607} : Finset ℕ)) : ¬p∣n := by
    intro h
    exact out (by simpa only [Finset.mem_insert, Finset.mem_singleton] using small p hp h lt)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · have h64 : 64∣n.factorization 15391 := by
      let b : ℕ := (15391^32+1)/(2*5821144660004417)
      exact prior_exclude_pair hu wmem unique base 5821144660004417 b
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
        (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    have h128 : 128∣n.factorization 15391 := by
      exact lift_power (d:=64) hu wmem (q:=257) (by norm_num1) (by decide) (by decide +kernel)
        (forbidden 257 (by norm_num1) (by decide) (by decide)) h64
    have h256 : 256∣n.factorization 15391 := by
      exact lift_power (d:=128) hu wmem (q:=14593) (by norm_num1) (by decide) (by decide +kernel)
        (successor 14593 7297 (by norm_num1) (by decide) (by decide) (by decide) (by norm_num1) (by decide) (by decide +kernel) (successor 7297 41 (by norm_num1) (by decide) (by decide) (by decide) (by norm_num1) (by decide) (by decide +kernel) (forbidden 41 (by norm_num1) (by decide) (by decide)))) h128
    exact h256
  · have h64 : 64∣n.factorization 15619 := by
      exact lift_power (d:=32) hu wmem (q:=19777) (by norm_num1) (by decide) (by decide +kernel)
        (successor 19777 11 (by norm_num1) (by decide) (by decide) (by decide) (by norm_num1) (by decide) (by decide +kernel) (forbidden 11 (by norm_num1) (by decide) (by decide))) base
    have h128 : 128∣n.factorization 15619 := by
      exact lift_power (d:=64) hu wmem (q:=257) (by norm_num1) (by decide) (by decide +kernel)
        (forbidden 257 (by norm_num1) (by decide) (by decide)) h64
    have h256 : 256∣n.factorization 15619 := by
      exact lift_power (d:=128) hu wmem (q:=769) (by norm_num1) (by decide) (by decide +kernel)
        (forbidden 769 (by norm_num1) (by decide) (by decide)) h128
    exact h256
  · have h64 : 64∣n.factorization 16651 := by
      exact lift_power (d:=32) hu wmem (q:=3137) (by norm_num1) (by decide) (by decide +kernel)
        (bounded 3137 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) base
    have h128 : 128∣n.factorization 16651 := by
      exact lift_power (d:=64) hu wmem (q:=938881) (by norm_num1) (by decide) (by decide +kernel)
        (successor 938881 199 (by norm_num1) (by decide) (by decide) (by decide) (by norm_num1) (by decide) (by decide +kernel) (forbidden 199 (by norm_num1) (by decide) (by decide))) h64
    have h256 : 256∣n.factorization 16651 := by
      exact lift_power (d:=128) hu wmem (q:=257) (by norm_num1) (by decide) (by decide +kernel)
        (forbidden 257 (by norm_num1) (by decide) (by decide)) h128
    have h512 : 512∣n.factorization 16651 := by
      exact lift_power (d:=256) hu wmem (q:=3053621761) priorPrime_3053621761 (by decide) (by decide +kernel)
        (successor 3053621761 1526810881 priorPrime_3053621761 (by decide) (by decide) (by decide) priorPrime_1526810881 (by decide) (by decide +kernel) (successor 1526810881 763405441 priorPrime_1526810881 (by decide) (by decide) (by decide) priorPrime_763405441 (by decide) (by decide +kernel) (successor 763405441 12312991 priorPrime_763405441 (by decide) (by decide) (by decide) priorPrime_12312991 (by decide) (by decide +kernel) (successor 12312991 67 priorPrime_12312991 (by decide) (by decide) (by decide) (by norm_num1) (by decide) (by decide +kernel) (forbidden 67 (by norm_num1) (by decide) (by decide)))))) h256
    exact h512
  · have h64 : 64∣n.factorization 17029 := by
      exact lift_power (d:=32) hu wmem (q:=257) (by norm_num1) (by decide) (by decide +kernel)
        (forbidden 257 (by norm_num1) (by decide) (by decide)) base
    exact h64
  · exact base
  · have h64 : 64∣n.factorization 18121 := by
      exact lift_power (d:=32) hu wmem (q:=3329) (by norm_num1) (by decide) (by decide +kernel)
        (bounded 3329 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) base
    have h128 : 128∣n.factorization 18121 := by
      exact lift_power (d:=64) hu wmem (q:=2689) (by norm_num1) (by decide) (by decide +kernel)
        (successor 2689 269 (by norm_num1) (by decide) (by decide) (by decide) (by norm_num1) (by decide) (by decide +kernel) (forbidden 269 (by norm_num1) (by decide) (by decide))) h64
    have h256 : 256∣n.factorization 18121 := by
      exact lift_power (d:=128) hu wmem (q:=257) (by norm_num1) (by decide) (by decide +kernel)
        (forbidden 257 (by norm_num1) (by decide) (by decide)) h128
    have h512 : 512∣n.factorization 18121 := by
      exact lift_power (d:=256) hu wmem (q:=9188353) priorPrime_9188353 (by decide) (by decide +kernel)
        (successor 9188353 656311 priorPrime_9188353 (by decide) (by decide) (by decide) (by norm_num1) (by decide) (by decide +kernel) (successor 656311 82039 (by norm_num1) (by decide) (by decide) (by decide) (by norm_num1) (by decide) (by decide +kernel) (successor 82039 293 (by norm_num1) (by decide) (by decide) (by decide) (by norm_num1) (by decide) (by decide +kernel) (forbidden 293 (by norm_num1) (by decide) (by decide))))) h256
    exact h512

end Erdos1052SixExponents

/- Modular order and recursive Lucas certificates for the 15391 branch. Daniel Zagaynov, with OpenAI Codex. Witnesses agree with the signed three-band proof. -/

namespace Erdos1052UpgradeOrders

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_1239619 : Nat.Prime 1239619 := by
  refine lucas_primality 1239619 (2 : ZMod 1239619) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 1239619 - 1 = [2^1, 3^1, 206603^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_1519277 : Nat.Prime 1519277 := by
  refine lucas_primality 1519277 (2 : ZMod 1519277) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 1519277 - 1 = [2^2, 11^2, 43^1, 73^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_1557973 : Nat.Prime 1557973 := by
  refine lucas_primality 1557973 (2 : ZMod 1557973) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 1557973 - 1 = [2^2, 3^2, 13^1, 3329^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_1652897 : Nat.Prime 1652897 := by
  refine lucas_primality 1652897 (3 : ZMod 1652897) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 1652897 - 1 = [2^5, 7^1, 47^1, 157^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_1679033 : Nat.Prime 1679033 := by
  refine lucas_primality 1679033 (3 : ZMod 1679033) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 1679033 - 1 = [2^3, 41^1, 5119^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_1868569 : Nat.Prime 1868569 := by
  refine lucas_primality 1868569 (11 : ZMod 1868569) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 1868569 - 1 = [2^3, 3^1, 13^1, 53^1, 113^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_2290927 : Nat.Prime 2290927 := by
  refine lucas_primality 2290927 (3 : ZMod 2290927) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 2290927 - 1 = [2^1, 3^1, 11^1, 103^1, 337^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_3153203 : Nat.Prime 3153203 := by
  refine lucas_primality 3153203 (2 : ZMod 3153203) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 3153203 - 1 = [2^1, 13^2, 19^1, 491^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_11259607 : Nat.Prime 11259607 := by
  refine lucas_primality 11259607 (3 : ZMod 11259607) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 11259607 - 1 = [2^1, 3^1, 71^1, 26431^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_21269879 : Nat.Prime 21269879 := by
  refine lucas_primality 21269879 (7 : ZMod 21269879) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 21269879 - 1 = [2^1, 7^1, 1519277^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_1519277).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_45038429 : Nat.Prime 45038429 := by
  refine lucas_primality 45038429 (2 : ZMod 45038429) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 45038429 - 1 = [2^2, 11259607^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_11259607).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_47973421 : Nat.Prime 47973421 := by
  refine lucas_primality 47973421 (2 : ZMod 47973421) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 47973421 - 1 = [2^2, 3^2, 5^1, 11^1, 24229^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_49584761 : Nat.Prime 49584761 := by
  refine lucas_primality 49584761 (3 : ZMod 49584761) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 49584761 - 1 = [2^3, 5^1, 1239619^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_1239619).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_55027127 : Nat.Prime 55027127 := by
  refine lucas_primality 55027127 (5 : ZMod 55027127) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 55027127 - 1 = [2^1, 7^1, 11^1, 357319^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_63064061 : Nat.Prime 63064061 := by
  refine lucas_primality 63064061 (2 : ZMod 63064061) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 63064061 - 1 = [2^2, 5^1, 3153203^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_3153203).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_90076859 : Nat.Prime 90076859 := by
  refine lucas_primality 90076859 (2 : ZMod 90076859) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 90076859 - 1 = [2^1, 45038429^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_45038429).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_180153719 : Nat.Prime 180153719 := by
  refine lucas_primality 180153719 (7 : ZMod 180153719) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 180153719 - 1 = [2^1, 90076859^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_90076859).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_244014559 : Nat.Prime 244014559 := by
  refine lucas_primality 244014559 (3 : ZMod 244014559) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 244014559 - 1 = [2^1, 3^1, 97^1, 227^1, 1847^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_260216347 : Nat.Prime 260216347 := by
  refine lucas_primality 260216347 (3 : ZMod 260216347) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 260216347 - 1 = [2^1, 3^1, 13^1, 47^1, 70981^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_854850173 : Nat.Prime 854850173 := by
  refine lucas_primality 854850173 (2 : ZMod 854850173) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 854850173 - 1 = [2^2, 11^1, 31^1, 626723^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_888630263 : Nat.Prime 888630263 := by
  refine lucas_primality 888630263 (5 : ZMod 888630263) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 888630263 - 1 = [2^1, 13^1, 479^1, 71353^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_1977326851 : Nat.Prime 1977326851 := by
  refine lucas_primality 1977326851 (10 : ZMod 1977326851) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 1977326851 - 1 = [2^1, 3^1, 5^2, 149^1, 88471^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_5331781579 : Nat.Prime 5331781579 := by
  refine lucas_primality 5331781579 (2 : ZMod 5331781579) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 5331781579 - 1 = [2^1, 3^1, 888630263^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_888630263).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_6816539713 : Nat.Prime 6816539713 := by
  refine lucas_primality 6816539713 (10 : ZMod 6816539713) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 6816539713 - 1 = [2^6, 3^1, 19^1, 1868569^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_1868569).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_7733695591 : Nat.Prime 7733695591 := by
  refine lucas_primality 7733695591 (3 : ZMod 7733695591) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 7733695591 - 1 = [2^1, 3^3, 5^1, 17^1, 19^1, 71^1, 1249^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_11863961107 : Nat.Prime 11863961107 := by
  refine lucas_primality 11863961107 (2 : ZMod 11863961107) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 11863961107 - 1 = [2^1, 3^1, 1977326851^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_1977326851).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_14673125249 : Nat.Prime 14673125249 := by
  refine lucas_primality 14673125249 (3 : ZMod 14673125249) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 14673125249 - 1 = [2^7, 137^1, 419^1, 1997^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_67065025793 : Nat.Prime 67065025793 := by
  refine lucas_primality 67065025793 (3 : ZMod 67065025793) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 67065025793 - 1 = [2^8, 397^1, 659881^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_144114881851 : Nat.Prime 144114881851 := by
  refine lucas_primality 144114881851 (2 : ZMod 144114881851) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 144114881851 - 1 = [2^1, 3^2, 5^2, 4933^1, 64921^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_370992718381 : Nat.Prime 370992718381 := by
  refine lucas_primality 370992718381 (2 : ZMod 370992718381) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 370992718381 - 1 = [2^2, 3^1, 5^1, 2699^1, 2290927^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_2290927).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_3204432629117 : Nat.Prime 3204432629117 := by
  refine lucas_primality 3204432629117 (2 : ZMod 3204432629117) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 3204432629117 - 1 = [2^2, 16699^1, 47973421^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_47973421).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_5764595274041 : Nat.Prime 5764595274041 := by
  refine lucas_primality 5764595274041 (3 : ZMod 5764595274041) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 5764595274041 - 1 = [2^3, 5^1, 144114881851^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_144114881851).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_11817185373491 : Nat.Prime 11817185373491 := by
  refine lucas_primality 11817185373491 (2 : ZMod 11817185373491) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 11817185373491 - 1 = [2^1, 5^1, 7^1, 29^1, 349^1, 2689^1, 6203^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_64088652582341 : Nat.Prime 64088652582341 := by
  refine lucas_primality 64088652582341 (3 : ZMod 64088652582341) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 64088652582341 - 1 = [2^2, 5^1, 3204432629117^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_3204432629117).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_90955385312569 : Nat.Prime 90955385312569 := by
  refine lucas_primality 90955385312569 (11 : ZMod 90955385312569) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 90955385312569 - 1 = [2^3, 3^1, 7^1, 107^1, 223^1, 653^1, 34747^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_801813947455489 : Nat.Prime 801813947455489 := by
  refine lucas_primality 801813947455489 (13 : ZMod 801813947455489) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 801813947455489 - 1 = [2^11, 3^1, 11^1, 11863961107^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_11863961107).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_5821144660004417 : Nat.Prime 5821144660004417 := by
  refine lucas_primality 5821144660004417 (3 : ZMod 5821144660004417) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 5821144660004417 - 1 = [2^6, 90955385312569^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_90955385312569).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_6666074382053633 : Nat.Prime 6666074382053633 := by
  refine lucas_primality 6666074382053633 (3 : ZMod 6666074382053633) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 6666074382053633 - 1 = [2^8, 7^1, 13^1, 37^1, 7733695591^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_7733695591).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_23109623290285313 : Nat.Prime 23109623290285313 := by
  refine lucas_primality 23109623290285313 (3 : ZMod 23109623290285313) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 23109623290285313 - 1 = [2^8, 11^1, 45553^1, 180153719^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_180153719).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_26854840255883987 : Nat.Prime 26854840255883987 := by
  refine lucas_primality 26854840255883987 (2 : ZMod 26854840255883987) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 26854840255883987 - 1 = [2^1, 55027127^1, 244014559^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_55027127).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_244014559).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_9567572924371262046017 : Nat.Prime 9567572924371262046017 := by
  refine lucas_primality 9567572924371262046017 (3 : ZMod 9567572924371262046017) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 9567572924371262046017 - 1 = [2^6, 47^1, 59^1, 63064061^1, 854850173^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_63064061).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_854850173).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_61695423024738889427969 : Nat.Prime 61695423024738889427969 := by
  refine lucas_primality 61695423024738889427969 (3 : ZMod 61695423024738889427969) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 61695423024738889427969 - 1 = [2^10, 23^1, 191^1, 811^1, 795071^1, 21269879^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_21269879).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_122445075691330203409903 : Nat.Prime 122445075691330203409903 := by
  refine lucas_primality 122445075691330203409903 (3 : ZMod 122445075691330203409903) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 122445075691330203409903 - 1 = [2^1, 3^2, 4903^1, 260216347^1, 5331781579^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_260216347).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_5331781579).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_240354122126478440333921 : Nat.Prime 240354122126478440333921 := by
  refine lucas_primality 240354122126478440333921 (3 : ZMod 240354122126478440333921) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 240354122126478440333921 - 1 = [2^5, 5^1, 23^1, 113^1, 1557973^1, 370992718381^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_1557973).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_370992718381).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_348665017821592658425003049 : Nat.Prime 348665017821592658425003049 := by
  refine lucas_primality 348665017821592658425003049 (3 : ZMod 348665017821592658425003049) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 348665017821592658425003049 - 1 = [2^3, 19^1, 117437^1, 1652897^1, 11817185373491^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_1652897).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_11817185373491).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_92609553085585404807668167557233 : Nat.Prime 92609553085585404807668167557233 := by
  refine lucas_primality 92609553085585404807668167557233 (3 : ZMod 92609553085585404807668167557233) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 92609553085585404807668167557233 - 1 = [2^4, 15667^1, 5764595274041^1, 64088652582341^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_5764595274041).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_64088652582341).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_535416213312509542183690815920257 : Nat.Prime 535416213312509542183690815920257 := by
  refine lucas_primality 535416213312509542183690815920257 (7 : ZMod 535416213312509542183690815920257) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 535416213312509542183690815920257 - 1 = [2^7, 3^2, 67^1, 181^1, 313^1, 122445075691330203409903^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_122445075691330203409903).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_356063940232051511850588363095762012429634316295269 : Nat.Prime 356063940232051511850588363095762012429634316295269 := by
  refine lucas_primality 356063940232051511850588363095762012429634316295269 (2 : ZMod 356063940232051511850588363095762012429634316295269) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 356063940232051511850588363095762012429634316295269 - 1 = [2^2, 3^1, 17^1, 19^1, 9811^1, 26854840255883987^1, 348665017821592658425003049^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_26854840255883987).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_348665017821592658425003049).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_347036209636062422126765701596624919383610384727682838909441 : Nat.Prime 347036209636062422126765701596624919383610384727682838909441 := by
  refine lucas_primality 347036209636062422126765701596624919383610384727682838909441 (37 : ZMod 347036209636062422126765701596624919383610384727682838909441) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 347036209636062422126765701596624919383610384727682838909441 - 1 = [2^9, 3^1, 5^1, 11^1, 83^1, 139^1, 356063940232051511850588363095762012429634316295269^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_356063940232051511850588363095762012429634316295269).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem cast_mod {q m : ℕ} (h : q ∣ m) (a : ℕ) :
    ((a % m : ℕ) : ZMod q) = (a : ZMod q) :=
  (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.of_dvd h (Nat.mod_modEq a m))

private theorem order_row_dvd {q m : ℕ} (hq : q.Prime) (hd : q ∣ m)
    (residue : ℕ → ℕ → ℕ → ℕ)
    (base : ∀ b e, residue 0 b e = 1)
    (step : ∀ k b e, residue (k+1) b e =
      if e%2=0 then residue k (b*b%m) (e/2) else b * residue k (b*b%m) (e/2) % m)
    (p j lo hi b inv : ℕ) (hp : p.Prime)
    (data : p^j < 2^lo ∧ p^(j+1) < 2^hi ∧ residue hi b (p^(j+1)) = 1 ∧
      (residue lo b (p^j) * inv) % m = (1+inv) % m) : p^(j+1) ∣ q-1 := by
  obtain ⟨lower,upper,top,inverse⟩ := data
  have residue_cast (k b e : ℕ) (size : e < 2^k) :
      ((residue k b e : ℕ) : ZMod q) = (b : ZMod q)^e := by
    induction k generalizing b e with
    | zero =>
      have e0 : e=0 := by simpa using size
      simp [base,e0]
    | succ k ih =>
      rw [pow_succ] at size
      rw [step]
      split_ifs with even
      · rw [ih _ _ (by omega), cast_mod hd, Nat.cast_mul, ←pow_two, ←pow_mul]
        congr 1
        omega
      · rw [cast_mod hd, Nat.cast_mul, ih _ _ (by omega), cast_mod hd, Nat.cast_mul, ←pow_two, ←pow_mul]
        rw [←pow_succ']
        congr 1
        omega
  let : Fact q.Prime := ⟨hq⟩
  let : Fact p.Prime := ⟨hp⟩
  have upperEq : (b : ZMod q) ^ (p ^ (j+1)) = 1 := by
    rw [←residue_cast hi b _ upper, top, Nat.cast_one]
  have lowerNe : (b : ZMod q) ^ (p ^ j) ≠ 1 := by
    intro trivialPower
    have eq := congrArg (fun x : ℕ => (x : ZMod q)) inverse
    change ((_ : ℕ) : ZMod q) = ((_ : ℕ) : ZMod q) at eq
    rw [cast_mod hd, cast_mod hd, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      residue_cast _ _ _ lower, trivialPower, one_mul] at eq
    have no : (1 : ZMod q) = 0 := by linear_combination -eq
    exact one_ne_zero no
  have bn : (b : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (pow_pos hp.pos _).ne'] at upperEq
    exact zero_ne_one upperEq
  rw [←orderOf_eq_prime_pow lowerNe upperEq]
  exact ZMod.orderOf_dvd_card_sub_one bn

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem congruence {q : ℕ} (hq : q.Prime) (hd : q ∣ (15391^256+1)/2) : 12196353344771400853643740536179764328161861969430942618665584447778930193855027071155508003978691718147999473343602295740903613410976511993760756518064626927476478748896387193107093621914545323418892359973155088719628761312459600490744108106292873386830826043699282304213370630003747824792125223449935221283754865925734946481908891054080 ∣ q-1 := by
  let m : ℕ := (15391^256+1)/2
  let residue : ℕ → ℕ → ℕ → ℕ := Nat.rec (fun _ _ => 1) (fun _ rec b e =>
    let t := rec (b*b%m) (e/2)
    if e%2=0 then t else b*t%m)
  have certify := order_row_dvd hq hd residue (fun _ _ => rfl) (fun _ _ _ => rfl)
  have row0 := certify 2 11 12 13
    3412035135277975825268408761564429626694342638982720049233979015491410663979166011776866395156943414709502055520436329585538323108758355839568377753040154437193400122418478287151877259074260902815615143889276008303702719385140688802668320008862135425589907480221899575904320158228376567389088978771153893707806435366295593721225072679176544587637716159760977154237577335689636725350719507711422090627503488245517378113493106946500675618353377205588667089228583879189698077957718907794586676745843231100711675894209595695704085820973282061321636085467792469003249869048767994845658096361749398383590657523427941272724592150605605940799629095409093984694274863228536759383148557242530219631550741115748151322921444008058748492958509693767006797450929071207313348936828641976573366874996803672403834943756406508608498130874738229690291254594666149752653149960116812412874861806367497084404123920167058566378278877729413383630183700900305028557619178757049141197025217385047981151420327568852838125044477042506563163764988557741494131084843472105178852015199166900867544253086
    2178966646657298595208915876180947409029961866345347005367528503382833329801026897917558525710136058117719882558816226483784439286997790127645795625459137439000056153117167521176007603507915208959169886699382782874728467162899898741405912498465858327351147289888394577797619652420699932346099428474829958040129919757484008309126319690525783180850331237960748133895985202546890204075000661776866183490759428870380574512587164647218546317195379731013385029339268489129964662272174610340571377269876293136020307932320699834787037167337487366281493670784678161952206326070547978148464004169635205505452254716490475802420092548627236256130879302414534709802025610093470026782924822648411673088897056240057435269843777340597084818683338569123519899994891339058470082768307261962965738580964231461928320419368478107612016828480883166536899610718444870451534272937739657541074616557639084757410381021432216044597417028057639981675445026932800946977972067000915747023561731415764265823813724876036603518764924184368442731490397553387825092794233687062299859393653477469453408040960 (by norm_num1)
    (by dsimp only [residue,m]; decide +kernel)
  have row1 := certify 3 3 5 7
    739402608552662348858554332063985430344690637290566382118575144529822478745578754173326151793945539975964349335989152484847334581797690623585249113913059885194260493515621397945430477764297201092652350505451095639538650436569668081941309423551294978102500018166590966473347685869182647798143613134402445731910694081377950014894332714926788634127012165602973522005168651933899842909737729040990721749736066243124605845791101553297326016852333938945688341640188590505761209761635716869998293858440814116948934479974904963873579439751800040878483246778462900604890722710694930046490260678507720033677784607207796713267491470847040156808884732853906501671701964504380864887146862695255544596897583520856918424281964284065148065812020470480802950732857091334825541193189578478733930881497555914158369083362806806425722931342021092161215385845351987377644179826989620497772030249510329458016512877719052565304044923454992460456798860474740784770126427823545600482107038310806766852512225013494237732572325305009100989240305764767416419526708586175079422361531554797820928318285
    3009991338159061197249690475228676418062054812357152076930846745903860872257852207467621340363367526668533979764429167406626663290997244142438562106775879426528165814179324255463217073981467700018051109530369652559680843795640665925579121577180597144822242777936346749448122734398960692183953268435321173609104715430900994707881680667940537480144917544988572756102167989402183147341356097815979206037654201099769281963959024227624530070840992470322793863579449008025991780171363454917739614658368491372891177568552979254510740242447530710295043024815121973861634034787241939582847037770260412368792249328350486545971111027195026953878076970670263871242457525511362233903688981317877282721170326560054759682354430241735679273663003194966480118719619249554313052313494689952887443976685330517326911595808402564129494968874134831063152129761061236409250332508118959824485441376057667507778948827819856041479731393591868976830909884519075187245651025100237078477304554498502428354935256864011129470643042926377751823182258460994081722746751729744447372134886873656007194554822 (by norm_num1)
    (by dsimp only [residue,m]; decide +kernel)
  have row2 := certify 5 0 1 3
    2331297344046611284980458912673344967837494022488038367834760500264224860436219481870954401970586085193859635118201200817856585830705303484152921198144910380423404893287394853561818629728974221160125146643405004085826997901050712602218811035151947383771608214880116977554764048218243532427683133829405850359657371998286235738569402970451016039958151145341869499742068555136459404164565752001678014181354466513224317941333465752940366572801063841389622592068962764534831326863742533989381911062663716942177443995222421688016306148706576372132486957304224725070265197669469746243091569949394507906765396217707825382968470249222632153998803130253935355992266791620841869397599376345745391982721212188937191160524053499192654286512947668510180519890816010039790243922219068397176884978108281811323692935757810979189448736219321920018063930423827477859253007414965441695811283687203371206674887432163057404349894088176782373160103240126067958928776928373046659541676981112767216319997449285900003720143484140730671042787174765329065561499901000616234076523689095261208455327888
    2522145397823415120584179736578934460040214649516958902620159001386959141643564386351722724509992662197638649749111198747630052246459310641534850127322593962419559558265728875136531380076738130681553040529343189522513046320606061877737016169193221283855582673822373388274764187245610861108491272497136344420572621790481864509701397257384090353088210282712201442009965437212607561252942042090989533433645021849379093288268587450984898646669618351576172288207379622766845855342290611131960282224175421062129878178246797329153386832956399966631724743263743113091348150867606939103405103607345455041274571557012414282965660621586561362045613767712242398465248654641597058053123940481258880033707500250732801411423148926742260133360848504645875118366896058904487216807417442508612509821680009477135806631124768446780353341524242892473134958640031036066389106001936996948223138177131377254565882302516843353222898739105641478922025152476441623625035203911618255339071255629932572096604870199180544917523495915786231984865783418809488483125021071621362975293211329808687965612525 (by norm_num1)
    (by dsimp only [residue,m]; decide +kernel)
  have row3 := certify 13 0 1 4
    1744056973055414135286407713869733378911397126648228794100390845373369959365715451877148177949378801615505905882151221233802040777860980559740704481364402332558821788680719037486784083955686320935475460927791115980245622246178628337362156769533777264567813277088951251090731845891329767900605930015946383239135303161600880350170660252702558573058770127460369028126135027755540242334241137129085822080020650884930753332997339729431121161495796831859274108691690215881123121624250933674115168868624540035626291578878796935286957300865158609697074402184238736163499561183454792468321808233887624590920912918989630020182417153273104788986730799057080116564817963752887749407520046291751457543283707224464849630958287204269425408558514846452681917930454684542454787936028375838387861022545417059666643883548698629724287617895882821864793995438341563026275983954715271425470796575455311510689019859404976105108891316140005774925535802997350551777599063988933358272660693278574105972856802138175136611311166937298091743855979853660625271406059573555383004710623106248831982707391
    3859884017756113437394047435284458935632956401178539983801052298585037512942585861519934534471430638908450527536788968150081317162548536025640276736322733579260740786173597751799288395763446513740112751268664700778749054692251461886812069760670217793423328863359101148420289052828568265522042383032547049451773036937211389217549435980973168730856039370512235303583777852843487310317722039610774159183416134083444059474660073126087981094443981075916237849516849166201637235968680061688106455106145471525748647496914334728672594847952278954915585277027910732882135402531273814273083487667527153469681245770348694998976607322396492739052501388338364040734993272722971902785836683882716783717838969824272576790098131667373586852615647254349888483246883003751490421327458744330400945378346289234891251701307611817504703264370230739011525722931654565569895491815186758091769037481426484558546457212168649710287431784369637576914206634137483682762844027901274357836806381326178216931646876465580086594358571389143886669083570721084194575401647146237333601454454959377421046255711 (by norm_num1)
    (by dsimp only [residue,m]; decide +kernel)
  have row4 := certify 17 0 1 5
    1572860962201882965545255135943586003855335299072119748924688243538266753044896278661328315441488842513957447884861703328636536050508605675366176860898582370649008306748306963176685995500521684141074596648848076778368871471072537233377139665441510675904391278023567886496778854708442129650414443339453650875156405205717988948762061063037514025270198276896076321214985954683293871657708092765487452623085643603208883577277803833841413397724560118592551200008504402736348705545914701101807022223417335007018704715461696610495452091816869841763917740338669587678956194424321233032299669274482062381965751768062314797206823398135188963204961211063161847424749173626631642350923997793182116662890615971757660961321503408746020803503666464212630322497046067744541991147081694031688289831904957173201448686677623726886136226138080384762044235940892813230453157437276434048352849205124156882680446745988516641226351147681364939014933999876314107308170565397980538240365558573351846006886751044861607157582407054400270425497382905082854529224883324358536817375038080772669469202428
    3666009224335383326556076944016540187109987403607463324655881221564384706002323784905738561493707266882190039124542701096187658102127859872061850126939546272741677358862122048278577815993168562539148852023826596483410698171556911697928823113914637374434912546526133025774311706347060465281643672089947034501387899184823053414604281351962022278482372779959243783833104819006492183200244290674940938620742317535531752805652777980376766500395130775276041361139665891714006267922565904572937447480084787430102168487751215354851687045686805503420675259556017421027037448088293459501054079876196469290210091982625697147017598880203508206615213941723338227245715594578039213910296879726320923951387907503376956192753824508884541875697374791297325327527495962731183092453736901281745520097860312809793217384395263444927699143187364305010232623785908914939951709162901063192562553121073295808603947015862467281047268330548921290511559477876570481794572739447750336388572755058898737018733015511074492547146782117368416183650071129181095595637889243612479890499077310803273500622379 (by norm_num1)
    (by dsimp only [residue,m]; decide +kernel)
  have row5 := certify 19 0 1 5
    4203983694382487851795345378294938461275344417650715701106536571335670860360685848331283615646891512018820217721580579641201083475282108437126055550068370549223067429194523593473022883871779857974753420883887305142173891739444044444309116945754001138713621014304293244853546107601548866464121419559140321908105274142996434439556742975761849778623579069521151669814191167045684599143259520815547455885493777569409897285452440820453933827016054425066670450010289109326329605663721582668323448115887055191412864558488449500363255357267427417258530513091238886557046469008756257924382880874697892403589458606365395598570024435943147155751600642411719785662698574096450042981709485787274801976506148057333887093160887295061458005631566627848893914761635101637090148071891632531965026222777055923596126705825985290537482026636185083588758600750838959932635757654002665882513710962206696564632513901154759823273813209080513074877302652290458683799243622801046654644035632372914663076733078307292149094497619526889622776802898647140553065938177820521883305957026677132584730448107
    125211889487703351335623658766685317049624045515928034321166547708009047255456823647479052046378821024922810587477175697839200686201041635934917318978309884670636209498903709331069308593729616835563479987591120931591778597086177957862495702129732115163442674053285291385758444339728731950531064556126400326034538831482864909828017164069046640885743469090062429761617577359030586075137093591285832553403907668395301158102356167577373118062524235651844241371190849342326974320126042121158843360759781981056479844034818336629663585059463474692103373792030735932435599808310648648012455676858870592384536962674621157580731199925355205178237675456002942005459234011201080107076251015172647505098766418788765246962733160140706260433823643748930796305402134673107086174933114800139233627178555715651152112301792440014670850338044639459897727944199847208355700991322917243153782313107790364615211436687597673388940480102916115427486452003179750511946720600475031091365656306516911290309587562704896674804626794584682766324347892443465857481809033700708844258025670876349037779882 (by norm_num1)
    (by dsimp only [residue,m]; decide +kernel)
  have row6 := certify 37 0 1 6
    1976480820795571688899103158711280700775436379392299096835589925389538708223271539762466258686035886929883051777945586401775757885734430890590486759966420547990749089239052327025755927355829694344649435289878687498404587458790752617717437358118161697100256224200210536994866017982094888339191432023964551474392951374545972060103400355075278113557145793005686953797411549791242053137239045149774479917816184974884570154011333693015514697893365182607236619274489791010106119675892397864037362333595845085917434760089650124722490297936215704463599313178124805859204802604421720666172208206653257963621569101061249045824403747066828686574534838407281770144604498798186388683225907748392563989802909288114386025305362032430231838664889114654256351304419043436307557048202702738687820982773715639642618574540683330299009780262376602900303408137651099381507521624399179966244352199776985815005123842569844342302099412341134447757501263226120768263769815775188485015037056014495109530105271834845180422040851404492861858580785372784400693734419425211612370429599502912118834914052
    3848716893163687049516451282750456389240590793219606597096699827538045348178729048364533594417372473274057274022181583867959721983756996694903687675152863780402865791956879992599194038475850381618309729467382278248762069086878768354149367162002489436156848940846311689984511752900111267644270791856178753117305100978994726806981678823211017186628995094003484432410034444397021571811075785286277419060589905360674181576774843073451993373132498956476433045124367637802770103449405786700901842188651287695192103537580881864512142663527835353348901533396703595559095767464825597582327604578806038850336885212869414391084995387468280258795483955159056765994477146861062793737797772591677887369622373003660578666708530953369655727822758166546353255514039001740476701284095005193116681803389779493283850394379300327815806386530705371609567109402368515347953715882120220129948329989279832168658185945976314129888921706881030101885644697154234988409059695529481494711881614732252816921267918929608822478448370506242566727652872405841104225503949597867677779022932884161280239054779 (by norm_num1)
    (by dsimp only [residue,m]; decide +kernel)
  have row7 := certify 149 0 1 8
    4026744019874539123370501578424983157991416816380197888188839805198876163815872334127249463297311894707831425202267259889947887736235072587241505188895933348445100415407415621416360940986112891002691424488383180367883471791293581501678422320168577434845483405661877293474534027875885283556575658109301091896152703289599249669764704714522761948189215728245996883147264176781738066265313135100484817649903319125782837674706926194708049345897990227795080600470033579940689790752751304869953368613785430925462048303721420732365009834779360420283446423315415963024832357891227996747271915928771145137675363992646104253737354894067387731050809207990723866898884261450414899067292799192044788694455008483934677786967145951282473048323081625156048143603738297625032037248041168481288400212235802338723281888601165527135685450800484968424850930953214452864462251098450639333374352245855867589922541529685502547433156865430859813185839028078131521257296731745952440768200373788015755599914168851385710470573761796607288893207145777819811353319375768927038550015939520736337490106892
    3955721816508768241428777300556193681519697813909827592063114918730032567246728513909460340433415419523467811931791662147464696236416715455081892154850128125363659763375761468790845774646366954710702065446325157085729803741338136768615041762295526138867383530301187000455000526833606363366839062181495679581606601061918153036890849526454426204352565809156414195081345590756046857328256716061234267632460958749617118762486574781499976266389627315336284824115362063287431359123111869987332047830955750216809376532621954936160761844178578580522169306729396077147266020378521724180173081016249864683301559518288366367969043896803311551225651679440125827278070729814233563244815600614784560971059073747307000647996895678961954273351817078593665304703205426154017097371699344124703751284113969802888392817433076486974833996588537859675449169815627382885829051946422309278044695129603476448954803495426283091667683692466527943602770437166210421923732402012356330770304687747175849459555844940831142607909045763607837734794341358399025299784334050446359062426264048608957649934024 (by norm_num1)
    (by dsimp only [residue,m]; decide +kernel)
  have row8 := certify 257 0 1 9
    844711277522274304245137555133746838383053951145932779769197440473187914991944768743101181783743808915102776604531412912226055998864483551663825891568926672132238951156294377533048693081997152332367724919948236169729284543879493930339388493187112050915131053469937844678836185590126129191075599311367189414774975451581167289350587447804463200885575213737364172344892044354079118602100849330922611361319588363445034439857233011010144276421414258178944088895775828679624926017880792516007438209496914061942445638925109767989688744355773090270305875229898953861727288585213414745547811487557182575332627730820479968063546531885096748495764340013502889833001958602088489073919328996756031179889611468568731088659315637609765924294521053488792668148011648939289389295923518511868010568545994466505031649481457098826067286832315139656083303513276535166977794854573071788691029362884787876580007320163814186772173540826728745400752862033859825278280083472178642275215210139953719338879017323011302947241331858026251569821312472932712892431152336466312692008064653046893833924892
    4243358664789816213145960646705446032634628750013492999033449526164191439618530025098397220726549411661277947038019036034907286971397954400465584780025873741633866778709685380517095396944614924784536343060946293957990106283244124972771308408749086483928335572751762759539430903706122376707934064059333132949957316492206688201217924139245025464773990527532507653421221236649585035274464894814662161707986403265293083070993797162504457539318696412508857704199527832615963513461716267128329693660766827574260083330437803704451022140623475106328203184358836444121595934619050018340239499978900797735672802364085793997003850219281992297365232639322993202921543426301417586763991557421813455792502424408549296140371030628605858237347243083193864419662420471219675296140559785074864585467304842589008401025199823681950812041577994920684413552896952394168529761301389186186076196329354963807965916175035172397289052261972956625565291659684609433408119108668523841132817269373115106719649241451260603796561913399010095461953736561885787158355023891346855856730502186822125199247984 (by norm_num1)
    (by dsimp only [residue,m]; decide +kernel)
  have row9 := certify 293 0 1 9
    420439966864435313238633184460285115471246824088447266492019990591036659043745734876140450485943776629289404775977428559118014998948823493701253667714620661699000269497260270346770812037106650696305539793220081793887583719083549269459541920410758836887618906546180595134433842509215473423160258538146494327048135074062260913512512198394996744492790103614098793256733301495130569573214369711940903630913344050512693103775442966940947281084180265003832077388879373854395073321977099390852924329981777786879877654595548890044018783207470586656171349966791006277109382841077612719029090298826574479614746976680041485535942935244872860742445296788217007093859228332989860225330019481611926213535075666050735898115148596613286809236163421507643611095965258667646560717586458915712642797530158779068965840262881645496018943673785172122321544719826521161916549571234414805985571835704022786071537231577649535847861945493384324153337384044327808203782027214776666778718889038547330181288494023641475834766737620741105022239608956387868374482295054496675112468421065376237975172926
    2332633214660169074757663215314569072229650553158183343849042592382773563238015402474300846044337713768495557465597478763883148087537634869938500254016127394547734624315974909065778817452487321538451697279787462258856007656483819320380112133533699442367143401300375195327557591883369999108562955426183945820023565459862136108874732127243163426032486092312381059235057230243882251264983585887095167808034420094841385884238720369084224517328221201721376310579886499490382024944951964691531294696314496119917538229192155208900103088726962060915025526214902530789996566987178408351528139803154741914936798811448422106001066732504970633176472477551443438060573949054677145431923893368923013247374594869382299447730741350933402952861024670050601953867100798409537472783890960984968600161802432459326244220937103455540523317364564739145455785807315385042626706341143436391809989746037171248565162737089806893973754379726617605327282887852384513853116326194550059635437202090080733446147219015312028027074974299954980748214469459912568323413122634299513584032404424321040369746602 (by norm_num1)
    (by dsimp only [residue,m]; decide +kernel)
  have row10 := certify 337 0 1 9
    196709427592021371792271590218094784884988060904234985436617316596618621833734993119654820101660298502819401716503392834471053001825311102299407252582983694281188136930428683669766135668337752709398137933977247992682894280427235279977057900567169027184901205934063035617133220175380496332194830056168494263749701029021295170038230879819061252230979627184815707531605648798998440823372299007907337666032429180919606825294653767655813593885489748226731409299553297365922141933083047278108312101377129213213276309399300938072380098873087115849967350395476424779055194169868671467164686396318542769048458984293454277462614549403548119435621171241473436255016431571586086709478452445431511106426582051507282256182110222730975496108864217932297127625056570735673652355498862476368262573941146850086586274958314245079064868016910151515098088022222087460277497551631620086681787239752369398377839705192705074442103319813520381266060237292248451647894873804109669115370119538380586258633640213220797989797342272672478023180387595350903850957302291537953382706576174742451536013735
    3968555081046566191281541400805946157886262768552886462443052834463090407943580144655257596955828618754997003097030750670110492497989981833986683025801248887641493015237772964178922518349571468169580467971984806080192542426460497094315867123261468433708781924542765869362616914576321985428736902134291886908936992629328151361546318797195841958848495152985164964533705748050093872545709440383414058126739965150566896110755206339507788361162427546663796936928446836953256937070095036825002702631957914031383661384644035269307902835839120699317624928244824850933635657098776463099178656561997774866610861950907412727850901817989975229719822249116242429612651451478200889682849479575670716302920171410958500880359413119868769687786833931912701739551248582864959841903451855229247830451174269892719708611227051628808148236093508200163298707716737559425128392325111987989819067818728695519506524498406491048461545330773009404412466614616475404291077540135425026914468276840184241606880469873656568910949238445378103962084595218982808560697731604276712946387334226976575603920414 (by norm_num1)
    (by dsimp only [residue,m]; decide +kernel)
  have row11 := certify 2713 0 1 12
    658806653872319893970141501639087122022556135174840177360976223667834114607569799821680662702284285354037436644034628573981084420266564193911863963931863251749539534560812397095124069151436970423915009434415490982420777488043851424809864121671841688475444100941114452152032117786030223478151507391885765661684943538119943846541131297397353745883042761480004685255187936349726788484061388496415827836591802998063689802586841506583502625152483235470742264578821858002810074529044154628764761033256668044552076989088460172046287289750285581680491099819222685976710311995797985977499410958813706409290357066904471563800784262061987627629549828200457525912351004635870806578691088093896491508564951473026064274204348963447785308340318534472132316604851228370656710871357007132407241758555199470334933030492564090105955465698139188248363578400409769663158875307423832796667535608781910627780116679766688684998055013655916729166551932907998481521936226150046773476318487607452755176817746332958678741534438780787594400289746043714217593493164164479740978463851606571902497878893
    1035769630005669837817449360017861498871879999545859300783886279148095262040621814928048580712664095287847198766438494348815934249391842402881093613679811792291872970138102791883150921343327180411741931594116052462851337842002629140935033624179324327594506461322327200181332853757645673177468018335975681991303255344088265738018453443412915028301571290196647885397614124271075338516549807997181723536913355414974384593008040441608184780382756438831094732427673342107311928137904363475864955124801055464564962064938531541659463082540638506321747762872465715615057463038804901392348579092594786653184246126843930731613282431132537325639162682336284397116355711137798947818461954339641015246006492100911559326143818696512638647541968285906505982243322855580652702847164236687668537909612095385971643006597851135915190728411269543312367645297706968527753841644582922604254482361890398021920730552496937482984747409502496544506355507187711985300612377154117350857631129944064926096566845298571721162952982538246521518665568978355949441474532480683376285765080677218411998999898 (by norm_num1)
    (by dsimp only [residue,m]; decide +kernel)
  have row12 := certify 3457 0 1 12
    2052627495387103975669785331301813644124685989685671993955707782454853963257482993529141376517638945917256326475366875447465364563620715156564589615810708848234544761248159683705724808238416327645898641841383159949159559854033808009774196452087568357829726735245574541005177398305323574908190619050353819506581139218704253727518740045200105808073997539412517526888074945913638313583106399208211245574883831917832220868058603492004784760819556763086523893650121685387864005621444505410477442361366390800677646802762603497125307398102786055094592978904934074178688001817113951666202202910545765353347091997944472858337459991522206601351851244180920701389490091741910094697239591578263959378130017772871091150326795176219619457915028883019254428274132103415284009353182705156349910756429960349684696352028121693693576260527203520330212684208689287072925010819872948462278380307636481833923034501297086313254139697756643611660701587891608926158553685520576368396970843050421622403689880583454104671022597957266627304670779511300628372665262012915785410392460531308892522111931
    1000254984511641455355739472548614476479871437673825875026988232382036291281956942115203562327215181919329216517257758571336946056201829063708839578984197592097159778812362472944731277881495564204942877938861856647758993175101252962543213487994730471809198344795273948596756158528346451579150107284409606702501843648772263797756790168149545783038517334179349946235380055553288171865264418357516691879800456422382136015504250885454664353886324856572228748350804728759702263672093302752803832216372636692679500179581723631566425842773605586789258122348568105162676912624805123550937121408335116377203761470368680450247354894546747757736992036978912978080691774170417103050864527817906050957932525020752357620578132492711487071978403488316941360107849003147026327603507937199546682685321883365222676191478454490942479182394621102101952268926664128131283419497390769703540293122861997004719898143316739280411441381278698386804573221971117998328702454786799643346354474227366534995757178014773882862021917309705305175786906556596504100282439360585018325442863168268732270798149 (by norm_num1)
    (by dsimp only [residue,m]; decide +kernel)
  have row13 := certify 14593 0 1 14
    2457012416539420971538582833670356129199038546253661272719879482920850922855608367570466234841387147281992821276152997041030171624805332609595981111420994587518234519601801245500930414969588358448027012660639898629509406144123443926735273524481173812147031230781937032199427426942220315433592096285077996101027239053020440387949669822523203599537968579793951328246267031090485333097549682797146133186479251765626141598626554551747605410137718792097649231943198101554672170845359899633646101343734257740011467419275393428266767301540398044272171893408044237580202906892904832466462520673182288291217632205565903564665219630420373511075422911278085991958864612170272969093975320537127627961443199766951404221296006963552546143607041637266418748139714957434286825438750745331110515651435495359332047792632792245234671297717509876641880572301482815409031445022065116047849373862525133646169521277235236855366304393002968628291035221909879815427734247118112992428732649475804820302661048663368981804726555209537184063322370743463608224804990704916626786019980870917242762572839
    415183528858805165707440796219839610243454581767728259128439568324926768560718894161765553138410955271224457395865835159844184116276873253492373928108037391637575092841122303914602902716375134061633350060857326744805383815772564375047570164518824749918418662642045137275103290116593769253400447980489208186480937659817836547377093749263082098518356490600816020655717949842418647570200486358150218607012517680696629171342180734705828330987616563727142916509617126793094439377507090153349002477180494323130269312654005096814165248859812628429544875520618508537409422243721887347768771292837106319795082947528604308911845100333143282339943936089205492723174577357954024250378791089657870394467860035189740518041300319302751264296441702024715435611410445399207089434198066326262145895562781734144427679962118528310684888851156075131564815536951276698498860439935273984932962788921066492395100832025471354159500620158544418594700090820545791250149174901903634433292397306634647527359910212927188355697993958216110494923033880298887247388049889264230312789453596092976527974571 (by norm_num1)
    (by dsimp only [residue,m]; decide +kernel)
  have row14 := certify 93281 0 1 17
    2224012801711479015104635809613763256669960498986096767815697583979889369866098756899999622648489766416150093299267617100764237889139634382978017574685010683023016982635273149287500824680316769707330319031657469841260303392408670549289353375673777702920762228537217143747374349428162875593625910281607126563744425182585773695281436342346892763797544775163100699265722922038700440880407836910818310709916211322043534910598379420005216491186097900926593853849984940540898559442757312127659182971158043065317128810981048332577943395139423403420066822421875116790790463639264743415624939041689732477259113925756202957382426876993540556730673076259457563027645358869631785146157398676432337812687022418286277243116243852781331908309830780571950694139289227916984813242890734025476342809330580951603733370150398813276114920786493862444869172003103481767183654854705359846622335838781029349565637071306172998351285890903293264151618408812476222061353627098841343401951556060362118010558863182137287306836007630547506071492978086573224773262426976920504214203297951193170296098713
    1240987515243410978206718651778460887499002718610457063420602266009824229119254179801258174358244986977566767084459834291477231429852436411799706759103560002865464244500046808627579891684040547064476449063269396927167635788751627529612163407663482968687439810696919480006686497194614274968859878448768387247675688276924233413925216556577388056965751462505391461852110686479437409769650400111932759800814778334083294907114236302955283096627285249858219985835453724086074392023986085891326204356876400627905429097076690187314089201794614764848313671963260315315669840246641757020628038587138878637087011609505310408163226375969484516793185105282598648530858882146646523098263558977554935241416525131716182816372861655005362006894759327671378548046923136660245199799324627204883761670730980744393164863172997809980395168066863453733239238623596119034858499795420332681088259632177839678875315121370799339614353034331002098949669439385499736936254209782604643635830725291525323054443069053118576582234850556526647836912522715214339151601684917948111799150567737518536249996632 (by norm_num1)
    (by dsimp only [residue,m]; decide +kernel)
  have row15 := certify 1679033 0 1 21
    2233010978668621442686538406540683538468737565973604257038637137726390344144241416057334571883861765438297587288519727021841776970124760450192072548983386973738440598358975601652117910350018009180124487947223221797376942944197657936226579655069745433611176148667081609136939448925095479889003076177168283832381549393621834082786790080149699226739487879958176240222062064952235474926769836019954296399054587176457238835034378946978982903414699688714123249527976470696978788100427442524062284215600927437329791392568076998114679762318770582701354188446089662715948198156225554300747104015836271287676882949243536539743340414773930539625107607959149015443392258060325335091239707236518801609893110856230789427460172205787398390406166721718405101567336908209583191341820503370793075324109759999344377440848568209788346341424311348030202256160780381313161309336033436409593100347230532261479003225064631649641912918963637102815096064844168998526519362698802346678186154189202009976563976409890974655572416129259514069084635872535022202482569652549785302895163621617515467441146
    2563683310553306036004559334043220760942508559297877718778478321534072265506951973541991571184245376943441456002016776107081700899856240597547578890206290643180294042745708327793558338705072602137854337739972555489735350891384244841671746996299125523902414140487183021866209152198499960668539184933649940016636301951565195122214135725650106132226382473729107691268528906341941916986612597083714355428379309297551602464633777807518836087497045067218747717860663127815410821699562130106450067306528998179348801765181592190740572420594635836717827853125490788671556732993435895459968742942816796426972811724705593608225143261571034052812981281273864129540307768488591957756206680641947038845102852807436727820706736661654160533356983184321369253578845599204945549635144183378856853346790726409217878840907376479228922159661755434667135844978051117018885972606790030447950964376184248848326506085793183482463368945734132482214546645369548388413238011954243194913801502577537131373165052147840912851524149821855022326921027925770860225920174585807323976216014148743821222431821 prime_1679033
    (by dsimp only [residue,m]; decide +kernel)
  have row16 := certify 49584761 0 1 26
    3189922421661445329075321413065146630771050328888580994390384367126409216575255870647850543055566922464910456807186397003910131392971566499137132397146615346871317402899876174378166974124087080272390287355875547875868358985161746611190757777604360123254642289875150028939207740923065851590905244380685802917964994000545172853388470458332838044562205666434260262096637363899843459743624334856336074903088447075818263145826451057085688878410067056503609779108344296828949306093610121651068446059777425254629827577353522145265649235334345280291643408472054506568276699140507704294545189043432684741891622141275957554724714399647724960852182352671936074619465904784217836839081734990798874990744594951924748859407907709923564452262595929527907601604609495900145999050181127499201744282869781794683438870761969096427814103331320519579494907989077603868094688899712438353606111873050139573620284426941831283488810572452098060886425312842000969871474192696555688021801520176226286073760462333314377079082423025145888595204561252328969804541945185902407403629615585480378148975806
    414269777956705385963665285980336541203497458656400129306760397610483889319912422956066624492415084377226597264053174014255288885044358499016961014532219009744886070246079852746718204272216497543312518930456511236992225881928986859037735006848964957631353914728129380906428376899827934381070783452964516157665429671124917104627578046053470973067396558432267265384637376114787120073961437015098030865850792047067578236498037451065483344627232917374068479889443604359819712485836531200341644253828342255564558981575246858180245321376117421295647790234229061372465579744949784802126514248260559854353222063198987665885380299921953604704616621297091391152102256470463114682484135613685597496814756843083057527678168198431754488237289862876141294939763690146288726039380351681553791428331715833398593825319124323327752437908153511871909707521052926639185070905875064102919931964565579502552531184718042591246863883751053012056403750880966942860687361378546000998102557251865982305666003910982305651715009700107581651985556941134659072255096017001225475659556320600778873715322 prime_49584761
    (by dsimp only [residue,m]; decide +kernel)
  have row17 := certify 6816539713 0 1 33
    3378088166381828050136693841592360889140864100115835917643762267521273400407739269153920165205890532883962599791038421072137704139323572874644499946785434303078113937262487305284715523692336997342904957388621882387362018883765652947737589369026874516806784056759740330893133017673936653352418183379023345655553372183443738787717327083680590173642813533470563169721351027744354977948877032128508878511354634217372151894775143563925928234368489948301148438338107591573584354673740295348185236676651917521562702899410769674479073857550882292477104928202479615502866847642081535497068638813375352675563180849660847151850098439063151166325268940380011553527904231373358992562066075573530850247703657010943911701761941772967961900909058048674860395683390189204257297750760297094840439462214969552353078771254010551599425897589029540731164072047221186006979509737332307261932978139392794772785554253057249556813514221865456479388020000789682289511846639523986237185114033958796564054462516494841781748291912837020412537937224709184581730181640536026908720949312247173174656284592
    931623078330222958846601730115155619245960703264205001452957698953934472476175793210308779359306142153366779498300194093185056140650406014863671893509600924023071250923242905132548951824504839996701900328733008824130754062936530461703233504713869972176172524396702338677398455369086559623933407121615903816897484247634458452006826165808437671774261010131189643703896214579054520687075284085631557856352511649196804850114851115703111407074589035037488815095180051887253972694761490910235780710348099530232766008935147788553284204048522151364264206274885399915859744135822540049079447587455149433441028669659841937001255149908550618402987038686502576056023883451131466198218482981091115578459197558637295151492267535938145921912708839521076981227187233150630732428039472500656367747213661458165317876895650685272591205448034610138299240029005169360447778731116378658771503670605785415482835402457464241935508347111772051099970721131288380547895579158739212232558717773848919155162597717001007373396410606138217378705887583402816235342550350546941270304794793119557115505771 prime_6816539713
    (by dsimp only [residue,m]; decide +kernel)
  have row18 := certify 14673125249 0 1 34
    1279415041463485935584820448335275533008505990306440356410757063271515245441921500648768438737407571030705337657164031790653420295555404911778201849733000160325275379887799567442281229519096750339140993452365517704662823108715588761268766387208253121689120510440816186835807373444543140892945871678968310979515885274007365794165068781181648749681528675050130201862947183454019317150955119340898981942913217326599006647705937067254922230805666902527045074691741490565298559397034659185255802851535804538220577813703643855541338194227527962935676769397577507564945012451003342479086507381034818345491551707807867166036703956488108663079450586026004598913555300252769947657222283219385214377782972544146788631839140399397403146200527565946059425279984899321497309114484005311992653459878197301142954818489430743234195671407525789638842983906815658093583575790237140339719821737875276181369500467607923778042184562446341808472212255431397384199421692148647377143717340446129201072687101060318863976734231360528565994459594850927929244987977111690299158062018497020518125151070
    3764753421469448664203842767456830306082837419390737737779840301290143360937273917084942408933718072040868245083027134005455322373401508813986513014782520959183841047720201748656609661773147266717042767800729270319389936626349809636383577470211350121155229840524010658561281172029619510606489015845061501314327078951642224245966913781749847909871602381416949380493459460828340798036792569412946201986927541294957780177741803787882534225015628464964693881795241889121463461075465159162907368260930269786177850913518899650869509816972746701516848770443290890411675975614095807644913192092867589867015628202318820819215454488106363907910833714693444602571416266057841910555856675937300548691459185186204863006077717648169417605879955868439938798206652799158465942597928931698264742735114775035737496520378080593737864445537364057525840057751579412935248816535880956341365853380355707582095169862338649116429593708849765627080194074681561682692036531794550800765999094407653705469167787969486713565840902284420746652176736654165103192772861046281728092274466782536237019359247 prime_14673125249
    (by dsimp only [residue,m]; decide +kernel)
  have row19 := certify 67065025793 0 1 36
    3513120581086267308468352959289729333629173084956515491851230318634898958267134073586618426118473705957143839659646697008693315300644096866784508565668009669232088366201245946931863627861554521291815781819211787013289514572070623059930097104820591645301435919787028172968815709262750255680134157254025267814903644292647035947292650977262419040988964118563521908440585757610354214174744057016023502203834354936790287711566550979717650797595094218923830132421934525042224740268621197868624629948909597595507902027503689603129621715360392532656845161682712726831961852552193822323765295087350859243863989090015872243439861673730755973725029537796935366626043615782479487123234300520375478200452179021563312108967828625175472258520688623451224677298983427644427275497688912830480696084636592493222609218719613321862700527222819299348069075246477311425093060298363368343963908162484410847628153102871424646455623228575542684921879720003406443082663604015791821541603613620193241796538454488833197784401149529594999470592772533466207237543993243055594282455381588221185843215891
    3232659108398040211765865514726546225722980989963311987063952630271561519606245255084473792060550320241515442089842354551999448268180777209495660446992316061787923818448039605109203934856457106503966855667339919354425349361664072721502247981578121252811591290479093236533849486846826086245216238146541402045423969912574594387098833230632219641667549996191393692638701181726777151988025855298384391897936083036499095636138108200298603176584803559609424189132576240862371833689126352381755993175436661216710932462020407763277905753633901177958925747712871600470386274150511216754106871533567429225916971830207384644440623071839961131453504181135665120341549380949421633425915187356662427775056728257128369502931055813493336144813601374922868849912524471702253083281686440672018210746687273895396883371994888444831194434953071417283620932131767374051367703692067275542372824874976036902288288337244482751192735909740327691934400762589826301129349930778222279967710063581849563297775611210243356210481316938137083472135855360674394890307304590441777356087870205420322729218083 prime_67065025793
    (by dsimp only [residue,m]; decide +kernel)
  have row20 := certify 801813947455489 0 1 50
    4005246667922620780532809266916109794089962120069192468912690712178988209039504313064386686533351810005662395586090241824264339259436256055286593297393420649996698671739354894985022429947968134674068231737037281093183452742121423277425694215640753279457251478742720682910530433251421262912141443614647654172051547324113003735182801814876966341436086994116983974270073945447600033525364257120109848341559661046511604414007304492733400340598151652623953733536828720600079958331221585443061817954466646116113060231817616531697331480351455684740209692819667143226319339696426869418887219661779045717162711312919036304845849251057789244148787681050422055567936834625722832692419714245678436758341715799292070533161521026117273998651689106915925612152847746550122443326534649034262130501378915405445134236476774715818042694225914074291414669945967389775765051752031247704629624825247105740109650174281030458028190384471666324489449557567710858140762927512029511976654664941902279640062976289773451506509274546476171922963371922773086101513975287367201371366524685209675344259271
    3273939231542986212139372952598074063947504936801994743625252067373555609911384408121291299944883911234891160676986982352144279806753497246274001609270344025136274942998987082717020962254445149610215035495404030387158575203007631254684146669186793334005288871207437171707320007761227391078399901422456971257834485569334017684428466374059554416037799675507128563096495291156395835007235915308781017952121531474945996875729538748381280295822399795270452964578509499493609951406235697341531354746169067247356453807372466582793269451245092721813777452723255833145192236413325763971199153663269295937122158884960594119497636510829544094099177112998276233769047859297257952565783476491646898862596728130990526465204118333878705946729113152164668519438729337326107359126443906034268288846429618753335493215036836907046618109304085509536801190352198863685267058498945266284469355612781436621725232178957462533945304473632776980612966673649939005778916644070864254465898178050959920521954061669604302124934545550647212937987327318464570248561792414135263070827059034932158166095768 prime_801813947455489
    (by dsimp only [residue,m]; decide +kernel)
  have row21 := certify 5821144660004417 0 1 53
    85775037346151485750345143305102703203787066666147132274540941989734090434515172869834180773360568869795725330524724645866580432667481214884196218976608101257408141716746612499950586788216545601373515772654638441332578868726644066217792155484787513128931102471016071858080024237499705953526418961330664975471674513595870285847041847538364580475214808615075535767670960106716808022158829202147058098304486145932081322865739319705121884189246279084837631880361811313881419677341305724447189519903923801159555536145382295115760649140137352360634048411119881299325978356829384576684774497550041402814216452460340361785241809895556679415396814721977528425178226885475054578593199164367391111171375753433902006741104429964789364600400641126518224402557803324643189487221868491952140686360556188596885852877387557266262222900118332358623091729544792698571514865220512690527972331449411945886849360104350922817075015775741086692105522633105515280219147333944413507641068906434912728857939309572201063249730445837305031143822966528905907714853508227808984916374521424727379054328
    3301163847864228078986643172140928807655066603920151837666158182188953847526176184732723555476297318782285995608554329648642748721907601957685900582139598811464798376097648304967697912530494964712100596122131205448172084674031147227225624317213234883879313871273212949235083156026134458817724774885577970440310423108835038099332826152766979495950041013485706176212086643313503823203769417933226359940198946297979697789633158600887244173047994714795570055357318252101099743275093316085111062912645020044181986028917947488946750082911758387677866721721213908377579542872725946953601130737204636165766008274793559115439624571328842817028645312725934715745345593771165648505007646744126338858275000833706756996687086976040769910450079562905633835350343636994330979699172192396153567213899288800474383804376817959553446084531091774531911649722930465737497336999375170956755282246903345953355882580816900028523206717989565166113873939748399057523457157760392034731578589162746287035161423130381358856860171952225636378864356891833684153671299043372451564142977204765850430767665 prime_5821144660004417
    (by dsimp only [residue,m]; decide +kernel)
  have row22 := certify 6666074382053633 0 1 53
    3604361519519422557173796699031269961821466645350481692705992915941418152108777026359611394418437501340203547453466674952382507230279290421184445357924685678701657131286565840722962898648156193143080768630413339154155797584863604978162577069654956130228802144870717560494272810779921120226730250904540382394842891277796125793402128801965447614101252129791941412169854543178778217211876438792902192646740264862364438728179888773222904414070579996956559762172183654643048168965320163135688319561916426458272469807360677440653586435263648372584126647089958368298020632728126736414061714980938936987281398544048711483408141839387512233965255005800527300166480101713963423026286799581277701868136632393473850035042075714364589803806586059556804045473169782440561043522327155575842462507189910137713575484386371879616352644589213665442773290949083401897729414973364367503201125223663994180716274558192770097453261777084823618952375172661334910591944308816280663728896480264503483793365607266439153039559687332215394838725603369736989886565367701398355550220165725344224916083959
    1113201907427366125772910738534153483447558734574882197740343508426880718694581508140354197699568485170989868333550692461509831959692540967490113186771967893386652632446948300134184335312877549301815519215850040341203652610039316103693702564786424398469388684453522500454049639449919096528853927910210565692609551443470041479384412895268324320918211965557267942074742130376187723854998071164000881843017621088978388275302440509383252838996366455724842045844491030618049062787587081896541083994189906748578021142366897313916628845484808577813341145382365585432818162342441416831176890079869016341633462962259635618231809885155813831139587763542592096198299970223928547420992849504593273119211156815647041995980641766386518397039246601778257913589051317968897270496011459814945343211156410037613141134666480542039639946082316157717187111777060613535462614779533837024448689211241869874427204685200666806552721167214635599887118415534983657180473652668073726881805819540374143549411580435605559010138243827100611842589915578561206080521315854763926519027979633171845141232970 prime_6666074382053633
    (by dsimp only [residue,m]; decide +kernel)
  have row23 := certify 23109623290285313 0 1 55
    1525019002301768546283026902889799013964190996902422141501160288674810842517438543323420970389927964481266376520873121912598319847321756454644434364256140515305730359822973915835735578003231173450820760348768778256618731395336025276612718115964369330803904801300537049895119728765809235517113926976530415163808531763891583358638571426902632522643834317601402143583399369691642202090676471835877754868014623559475069176627960050549130966543958281750309911169707164933244433973900033228137372218040990405982675890464242564400299620590054472782449964412833054719103004030286586848490714854601528469088183665848485110948549525258764723867636322648350952108535042486186080237294220604455422743244542372725382898338990338182825992215104253617788541287345917509844455561039263368322935840372383883042454709612427799414620487201842176513716498875760401219005548601873454354323183934409505423463664719553695624367449439122761938782520159694063325858565329049311836136112957153658339364243882322177805588752291983232754174257312981505638949659687734324004401344421370152201306990699
    849145363303574055466020962597439683205391053130183735283433862598513809552493252241135867340846956899103939048768972262535241351425892133773360161666589194607341081401095219433159600674568357457075634176376974497235383505295578701839327421033477268844673459128984376388783262466071471135616532455950211765627960368313528465069288123272888258667639642742010929002812414926012037844866019600704331131460274739768543497982836552432742541303303120259530603533973667917601714253561231467539949692711408148236891056531494230914895171895526572040047836120041731722608338579042916800014068012034114913114407550055758617842741274855559799870038933592166122922442100682778331711039533085973627899776174061213065549611299380245527739055980093282169935165647242347174068173788049232568139407449841449266373782483737884417667266626842704476956039586891609950440001359593938318982981061091705354415737762096043896059640828460793601399771780473252413595200356276188483479198428582356567709489485023309164157869893135464347844062010275871210404133108535083588504108080640358557062894503 prime_23109623290285313
    (by dsimp only [residue,m]; decide +kernel)
  have row24 := certify 9567572924371262046017 0 1 74
    3960567495974145974479030109365762663629833278389858033292060558556018673785206842200352780762040506607424770273787495871836422499985234600833720623924214317481188875990388479798018147359084982291361780307162991002094177432240269678379866977002411346392917849061497683511428285647439927706509768175904032025877600281809389893019207495591811972005136748299600163560870784896808752318083852305807585671952895720109904352858807283922727596734329711134888215111521137492640330805432753782422938519539886976159902643015457447989633829291159049090182053032780131160312896853683779119125718365524236429242517245981485260509068673604128821231323698415042258593843892514396512958265997066676462173685837304322653194402820327882257547916253941444871016705919249560211191863793238461041545677266426849077733642705761088785264548810729372414816804798508137891150091131156750528839842375733467767979366834479958222093326848718066132458904210090011350912519826454635271243420362006849589987864733289230202168575705601130588935056759677118434106015455466223652910014102124728216838465285
    769145129360995089864717914835739151074552114551161708761386206703261448489328112179373866364774177854517155431332103448249528536717915410214398495402065139766739145121146731689504259827497994607846233241271943180128696551035872122074707312072567625966452019663901587720519506192475065473840471211407310178743808400716449439021308578638013055979747368757788783677874756730309289422439532818596168483497533406465998502549997957052345129332812653457378906013211264909554131000600523917254968315151448763398963228516883658898378913207360867674552655587727258214418776653191885956241270122091006535208623676092402705983634250526066766573058603014348220110520004861993409140908588169664422171195356874377926652120698292747813669704710688278033322110941137703541514537962470290074258847674374680890872702347769024612146823006888794108782652745930059373804510699087190967337366252784779719066854966338780610867548640115346533541103127045295096190303805890986113750031299351207865638964230219147647501192485335577365333867485467921549528067370998866956679822762166308744524125070 prime_9567572924371262046017
    (by dsimp only [residue,m]; decide +kernel)
  have row25 := certify 61695423024738889427969 0 1 76
    1237182154501909961308947863622999337038211703138120010669987053076932815359780365739480932641337378889371220839528785820074664691041702044969980291258889265257446152539881561400525372669328520187325896432120559646176253002270440831044091896776910411460986457820464661060491778253107000705505910617924412567792124854497517246326249816549841091122539028381310929527630064866761358220502464278378442932949458674975672019371677807465024327587350539867828343810745211190225118724293904469615331531084798516922629890010371788161338027883937197729512125557088977126671998561429456756208312365367908747779994441343938704688031351679662200355338542246007892263890880794433466438641600813624057316682751003442410449616912731695400706037178375883689841622865023158939659022716629142202896163645757052394128043963363447903852518666386750901255199182539444637171916406618457497127810456839650110056688912716843122433700097654403829530464121880954801686145956649396130717869125088767193871332941924040334351929299039357957993794021980715419635063631299422919541866553623024461722990489
    1045196486615154814124261821640628904205527596132300295103658164543179889330207730964585107101541895355713645660760499064225447311799318033583965508771495997950299270390675504069795842760481895216914095430848742143090674375933321904517596974650449466777754214047869512571102529998197266114999529781349570247217832258424584173769360985637652386268561952122898188290045392347197755534941409997857942428618475606183870878372897880306012625248900918022071044235486165293534117896962671036340491159801394684990631504720254912337838004190430574308180861017487333306063119812270732369370701353319458750875660756215903881098679952588423769724241994866454720889381944738595826337932957362345591657403507413105325647241100504743145456502756576915680500568587157951129171065951742045697477908760563334690893495462508056075986719024927576946206412567919688647591438345582387157743448836378970705169895070428249326583925170102754080222532696147404817779022448254880641849556305410593226229001156488019868043494050255941075013215113720080583615976759735519680104226777819561509808982335 prime_61695423024738889427969
    (by dsimp only [residue,m]; decide +kernel)
  have row26 := certify 240354122126478440333921 0 1 78
    3173403109990248278129916962785607433509703942611968218071420948024417455618323020810671804242520022002750154519479933931090673340459310311651516346799543893556215735215334665596280313644098125572025379572682352849350686153925958395420802853121238983063147134968051023336038478237276865302077135136571025261440566780089129304220236730235634107418081222080134408076068126970657173775040592987181602278456905098835968631954526050383688336426286542718224105731579822285192262391684952445930499381957767205402809736609845466857872833017690156630620374770576117559751928353892909424572222716170849442802964639429431326570000288862127246537416115567423422284372453736016523426086634348112517002514142601551893479436409870450200935567684740816877321608016736851935657348258122253954175425027409851360990162526914915731972971686996772183931064198263006588375595677551201324370708313538287651479260315331734090917264144605840594904467101906246033953926275470410820223053311527022373412373703533032548764472890574121967670792667271184296004609270948206719939265799434459271289355586
    2684491176830883380482690478881251849701575145694124816112235201342183807019429229412068048573899986052860072607040126139785288663576288293053946309289096038398501959956338886520367271558759180627432415200520668277563174486502375187673566056061801292189536357620763193392112649021575391276323281912058292686247407530998556284931949419710663439688905066423820819639291433634932266384440523788761428510898721109459235975032107012670256281928467079768208898482551846318091739852454176501918326718685393912096726849259831225562328681600924430174025235239655307870362547901326459808768070234371214529750313940883972273009917214491047560784003151634927812130254577064945234323259825290994595597084719853619875013990030263168918493038550327850961121866590372142469622046152554965286940736620983344347285458875603198327646770332349210269725004476641297680704883812724993725717271000034371006993762792230531364948593642690003075409405127411867209026952245191373672417725590689589213352802131940765389055844500797443652904872372657081846426218256694564896386748889186672530133437795 prime_240354122126478440333921
    (by dsimp only [residue,m]; decide +kernel)
  have row27 := certify 92609553085585404807668167557233 0 1 107
    187720660836737049060791093225012974025895552267007949876548390164283644979867192230400758327540969435829802821299573422256010809721142297610169611153336295629857958429314718213383241923584056223669866232411261707688297158646615755944031248124049630380649434832744766229443689801357765942485976789695363286782390867547262671021716613353621434778331648011348326765785610577686915871518414937318196656380689792007400403270101665154894065513581986827368984915717102750734763294082069348785301552707110898472115961065066796004750181985028272181912714685615340689621170324829298069118905685464626628664733297302046897946246961510934834054367881376760737856466372991492129529890632057758669425706983677824754148334097462846594811108870126281572368433239747065253386906509069435105835103792419017221281438863908716040376027912965246634554625105834141551369361794179588454575078582103476569012788357513413366963163908506121446974755866985745373567106254461433769329895214668976465812670090575581725954931263839166746119429316770606678370610638916391262272145906310624774863805902
    3410070412918139629868324635689237670215583221370511717818141912373706105019726264695133718176208017743963477566033863348713190551470113042821542337113142067438564056660230079423663594744470099495536285719908762187089299072722379951062528456542074045966210242017066408218666582334651654069311021408903269358709472500713550262073263223444887736389610367725032413403975904325512906430711189863861411580766702256057921599501472760574847001269873214739930154827628266655666645639206320760683601665966708144615436442620640365677728539638025557847819775787166357403652226334138876272988589032404712303581873205701057430057652473548686077231333446655531212191180344494292143168174713261207745454732796976549151032859162492662129328637752576749562573699909759063836397996015707398504836863258404223373337577716778027996934939767146977785725595979084171486650532323535471324220881014167018662069037816424706767397782009713685396250839502651457307710938919734055955412045239348916212434412527087392452258638106425612965293457513488227485524332018829019933087199246321736095877881866 prime_92609553085585404807668167557233
    (by dsimp only [residue,m]; decide +kernel)
  have row28 := certify 535416213312509542183690815920257 0 1 109
    3278119713437802469740435760963055017578843785862325982963716410804901143996301386821508964831863911533700002399272036431495796457623044349332013930769485300195896098494257423845002209367588952119887595506632061494284968949820766992274694352336634346988558765566718197102353000715442555640694866048167754008405362088974023047617202230361947652561792429013241504820360897378528679753989264264920860029674021557668842679267098731699989086173991211110546470750097681586411676631179551398741060766302272736136590054669250200609192073187081170608382175728242816255322250990295811586157238678630068725152345320888411709654376358113957890256322613676838805101748963299787466390706196401037208564178842827632298170011747752647537642871526042619410474065663457080472524746218614636040411657130573157990026894213921089667373850799085868738663697425787243592140196888847833749059691433965158987096993457282194433687300646975381499964174132902408873972633540933178064202944602313788579829345792390550519425596297112157544871021627497731734954789355062079410733163256514494509222529910
    3112093426769438579055633395308586554715852523302953001303969850184007565169810340861724917463920959386361416840123912708865571880684183473971789526127310549594945379006985827627673441750818860555940816209844666678985624799292042499524032811241108672056898280642036535827188239887981354583354597951908271040136644842807991071483301619420977773077322861617332165692476651357271095849957349339886222805128172774865861193182695165246361481469044793820105206583885553922464967726404752513756857906294709230748699452202951810826595895270446386781556235624657566374387591627116799015984294103536469709369879597010844317119063723407241453810131414903362112986874786817412076974810093804489745924351828307057473222108393962988998138856017139090940344408467110247611888703435461994006469723987785674310668610087058376121228456934223187977243248716914282738093232170834629082135367569054266123910635675222956316660809141381120428069587788370034044290709686379354631570018621475497054129480402486774989617854416311547401947801307559970923848410196885165787791290127508083056730465080 prime_535416213312509542183690815920257
    (by dsimp only [residue,m]; decide +kernel)
  have row29 := certify 347036209636062422126765701596624919383610384727682838909441 0 1 198
    269842161079506745173765546570579536994963133249959496363896209527431485145936981755636991371801993787041529261372950311353860035172743957912148870336368091046979670431670658009698633207594788480701538424456086449086311013212789798719625347337252421464098670704657878993502711463644009599952964851525396962722599318558740631938705546743925237498258616620391488787309115051927468939542373874866305246695196332195020579026805667210168106255607461967879745266700521167472397297024879790510184526637297086339263026484126180547238461812826955909881798388523263949282340195807993712929471585163137474741205819809785543295889955092031698025858781585087943379754836368250520091112428177378381754945990569698089471037263133035445116669766169345469483717487034607603180616368555531096200143818100441203082828680267111464005430057335029775401797814352936435828510933410795663878084494647577788291494237160767452871503117403216029988753123741973479038933245869141018606410662551821684757510250517649116798480493817468659190963505498463285430114595307194950698292577172071708270469953
    2209447689278702675053808180622492269012829471938903744309978985013746848933459935389743378517252228200675713479551119987173053529172353665689339385933241456136827860182855343611476849146620691471721818567751934063779001545834030704267340611803915795270660069278355956330419226857029146484871065277546688645740555936337525158692214890352711863249287304025587347076319007563768338424048949884227135331513965106630423020620333181986920370985165921298488495558018393464683115086449176343625927279868051521922202483992683992154462261731829096418850557155617755819616808040221200840822679507532025093005731924818202290310404286789143235479580082080137029479277612661717353341904076781519246618040149406347793614849429062100943094480229496664881066840455368848215238696483023847810815084402758793035339906185074046699418885137722594269891175974801316779957252389858009203612944814105219822788715815587952321926033725207386224917805166145203647118975454176995517540054110462479555572535740265172227548818940710954523335378109324760157253153682361398531047111658989929187513921420 prime_347036209636062422126765701596624919383610384727682838909441
    (by dsimp only [residue,m]; decide +kernel)
  have known : 12196353344771400853643740536179764328161861969430942618665584447778930193855027071155508003978691718147999473343602295740903613410976511993760756518064626927476478748896387193107093621914545323418892359973155088719628761312459600490744108106292873386830826043699282304213370630003747824792125223449935221283754865925734946481908891054080 = ([2^(11+1), 3^(3+1), 5^(0+1), 13^(0+1), 17^(0+1), 19^(0+1), 37^(0+1), 149^(0+1), 257^(0+1), 293^(0+1), 337^(0+1), 2713^(0+1), 3457^(0+1), 14593^(0+1), 93281^(0+1), 1679033^(0+1), 49584761^(0+1), 6816539713^(0+1), 14673125249^(0+1), 67065025793^(0+1), 801813947455489^(0+1), 5821144660004417^(0+1), 6666074382053633^(0+1), 23109623290285313^(0+1), 9567572924371262046017^(0+1), 61695423024738889427969^(0+1), 240354122126478440333921^(0+1), 92609553085585404807668167557233^(0+1), 535416213312509542183690815920257^(0+1), 347036209636062422126765701596624919383610384727682838909441^(0+1)] : List ℕ).foldr Nat.lcm 1 := by decide +kernel
  rw [known]
  exact Nat.lcm_dvd row0 (Nat.lcm_dvd row1 (Nat.lcm_dvd row2 (Nat.lcm_dvd row3 (Nat.lcm_dvd row4 (Nat.lcm_dvd row5 (Nat.lcm_dvd row6 (Nat.lcm_dvd row7 (Nat.lcm_dvd row8 (Nat.lcm_dvd row9 (Nat.lcm_dvd row10 (Nat.lcm_dvd row11 (Nat.lcm_dvd row12 (Nat.lcm_dvd row13 (Nat.lcm_dvd row14 (Nat.lcm_dvd row15 (Nat.lcm_dvd row16 (Nat.lcm_dvd row17 (Nat.lcm_dvd row18 (Nat.lcm_dvd row19 (Nat.lcm_dvd row20 (Nat.lcm_dvd row21 (Nat.lcm_dvd row22 (Nat.lcm_dvd row23 (Nat.lcm_dvd row24 (Nat.lcm_dvd row25 (Nat.lcm_dvd row26 (Nat.lcm_dvd row27 (Nat.lcm_dvd row28 (Nat.lcm_dvd row29 (one_dvd _))))))))))))))))))))))))))))))

end Erdos1052UpgradeOrders

-- Integer polynomial certificates bounding the least prime factor in its Pocklington residue class.
private theorem lattice_no_small_divisor {p : ℕ} (hp : 1<p) (hdiv : p∣((15391^256+1)/2 : ℕ))
    (hsmall : p*p≤((15391^256+1)/2 : ℕ)) (hcong : 12196353344771400853643740536179764328161861969430942618665584447778930193855027071155508003978691718147999473343602295740903613410976511993760756518064626927476478748896387193107093621914545323418892359973155088719628761312459600490744108106292873386830826043699282304213370630003747824792125223449935221283754865925734946481908891054080∣p-1) : False := by
  let P : ℕ := ((15391^256+1)/2 : ℕ)
  let F : ℕ := 12196353344771400853643740536179764328161861969430942618665584447778930193855027071155508003978691718147999473343602295740903613410976511993760756518064626927476478748896387193107093621914545323418892359973155088719628761312459600490744108106292873386830826043699282304213370630003747824792125223449935221283754865925734946481908891054080
  change p ∣ P at hdiv
  change p*p ≤ P at hsmall
  change F ∣ p-1 at hcong
  let value (cs : List ℤ) (x : ℤ) : ℤ := cs.foldr (fun a b => a+x*b) 0
  let upper (cs : List ℤ) (x : ℕ) : ℕ := cs.foldr (fun a b => a.natAbs+x*b) 0

  have value_bound (cs : List ℤ) {x hi : ℕ} (hx : x≤hi) :
      (value cs x).natAbs ≤ upper cs hi := by
    induction cs with
    | nil => simp [value,upper]
    | cons a cs ih =>
      change (a+(x:ℤ)*value cs x).natAbs ≤ a.natAbs+hi*upper cs hi
      apply (Int.natAbs_add_le _ _).trans
      rw [Int.natAbs_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul hx ih) _

  have value_congr (cs : List ℤ) {x y : ℤ} (h : x ≡ y [ZMOD 2]) :
      value cs x ≡ value cs y [ZMOD 2] := by
    induction cs with
    | nil => rfl
    | cons a cs ih => exact (Int.ModEq.refl a).add (h.mul ih)

  have value_ne (cs : List ℤ) (h₀ : value cs 0%2=1) (h₁ : value cs 1%2=1)
      (x : ℤ) : value cs x ≠ 0 := by
    intro zero
    have h : x ≡ x%2 [ZMOD 2] := by simp [Int.ModEq]
    have r := value_congr cs h
    change value cs x%2 = value cs (x%2)%2 at r
    rw [zero] at r
    have rem := Int.emod_nonneg x (by decide : (2:ℤ)≠0)
    have rem' := Int.emod_lt_of_pos x (by decide : (0:ℤ)<2)
    rcases (show x%2=0 ∨ x%2=1 by omega) with a|a
    · rw [a,h₀] at r; contradiction
    · rw [a,h₁] at r; contradiction

  have forbidden (cs : List ℤ) {x lo hi p m : ℕ} (lo' : lo≤x) (hi' : x≤hi)
      (peq : p=F*x+1) (odd₀ : value cs 0%2=1) (odd₁ : value cs 1%2=1)
      (bound : upper cs hi < (F*lo+1)^m) (divisor : (p:ℤ)^m∣value cs x) : False := by
    have d : p^m∣(value cs x).natAbs := by simpa [Int.natAbs_pow] using (Int.natAbs_dvd_natAbs.mpr divisor)
    have lower := Nat.le_of_dvd (Int.natAbs_pos.mpr (value_ne cs odd₀ odd₁ x)) d
    have h : (F*lo+1)^m ≤ p^m := by rw [peq]; exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ lo') _) _
    exact (not_lt_of_ge h) ((lower.trans (value_bound cs hi')).trans_lt bound)


  /- Every basis polynomial at x is divisible by dᵐ when d divides both n and x−r. -/
  let coefficients2 (n r v0 v1 v2 v3 v4 : ℤ) : List ℤ := [
      v0*n^2 + v1*n*(-r) + v2*(-r)^2,
      v1*n + v2*2*(-r) + v3*(-r)^2,
      v2 + v3*2*(-r) + v4*(-r)^2,
      v3 + v4*2*(-r),
      v4]

  have expand2 (n r x v0 v1 v2 v3 v4 : ℤ) :
      value (coefficients2 n r v0 v1 v2 v3 v4) x = v0*n^2 + v1*n*(x-r) + v2*(x-r)^2 + v3*x*(x-r)^2 + v4*x^2*(x-r)^2 := by
    simp only [coefficients2,value,List.foldr_cons,List.foldr_nil]
    ring

  have basis_dvd2 {d n r x : ℤ} (hn : d∣n) (hx : d∣x-r) (v0 v1 v2 v3 v4 : ℤ) :
      d^2 ∣ value (coefficients2 n r v0 v1 v2 v3 v4) x := by
    rw [expand2]
    obtain ⟨u,hu⟩ := hn
    obtain ⟨y,hy⟩ := hx
    rw [hu,hy]
    exact ⟨v0*u^2 + v1*u*y + v2*y^2 + v3*x*y^2 + v4*x^2*y^2, by ring⟩

  let coefficients3 (n r v0 v1 v2 v3 v4 v5 : ℤ) : List ℤ := [
      v0*n^3 + v1*n^2*(-r) + v2*n*(-r)^2 + v3*(-r)^3,
      v1*n^2 + v2*n*2*(-r) + v3*3*(-r)^2 + v4*(-r)^3,
      v2*n + v3*3*(-r) + v4*3*(-r)^2 + v5*(-r)^3,
      v3 + v4*3*(-r) + v5*3*(-r)^2,
      v4 + v5*3*(-r),
      v5]

  have expand3 (n r x v0 v1 v2 v3 v4 v5 : ℤ) :
      value (coefficients3 n r v0 v1 v2 v3 v4 v5) x = v0*n^3 + v1*n^2*(x-r) + v2*n*(x-r)^2 + v3*(x-r)^3 + v4*x*(x-r)^3 + v5*x^2*(x-r)^3 := by
    simp only [coefficients3,value,List.foldr_cons,List.foldr_nil]
    ring

  have basis_dvd3 {d n r x : ℤ} (hn : d∣n) (hx : d∣x-r) (v0 v1 v2 v3 v4 v5 : ℤ) :
      d^3 ∣ value (coefficients3 n r v0 v1 v2 v3 v4 v5) x := by
    rw [expand3]
    obtain ⟨u,hu⟩ := hn
    obtain ⟨y,hy⟩ := hx
    rw [hu,hy]
    exact ⟨v0*u^3 + v1*u^2*y + v2*u*y^2 + v3*y^3 + v4*x*y^3 + v5*x^2*y^3, by ring⟩

  let r : ℤ := 357314450485550356837385027714619776294002395199767037669073887781015951419720535737514879913722698317972889879504446998420486354995048511929464370391564776957578792163088051607477340905043852659871244488705577558883148008179831567435385473012371222095662826580641488356068759195274865265544753148448456255766931165128936162014972851385226979386144788766007547864994016109036943499055337469590525317833970781716016469165932399203887272826076538524627028597542658017171527971740039845309814589605796506887053933338194579414208076629481817521332531781826818265466557923656122022564298083804949111204188490491610772447494936103303369524729987609555908964814391287705595820731109465158745218582462302597969788688561347024941995919901160449

  let band1 : List ℤ := coefficients2 (P:ℤ) r
    (23096931577730975410459492106424552954996108217929637470403977247385437899973053212279399766932130513546903746259746398129394968155141968589558600640415605533840686172697380554777878712846442595838070568307807362297512158112080889194069092120011950653752626958710725679596014380626581169393054240438062113974212788576274987195873096202758869616376068478624437414775818571543453697634205864461626828602010876855609945728123715838883382065992485407750371860255984225407633015054842392871154724139235609377666624794630090253334212906113835724956731547639001392645239130886769559713769510872920637309607400522228720961879375856821922825296058857984197916107711446156325528382517539621799747211377045383400802258091818666773043251798235962800788621339568912132383840913814237895467275790581566379347584046856226498516106661347692580680579651571716019043324696198791320100368191428804979231327694225112820722541626451094714500612286486636999639087689300169163407959453330328740029416353044504021369521923312723659354495500415449261781114069292113219628247266845588195812282470810161393033288379956327966722783566104377325705992670294830339157050864881711179283796567201876687875987078611236165762290744118457949432949276478325335591513502114060976280937926231061751645005491428900317041) (1126793354808061482461408561931356183245671398990664932607510184308774761362137108373169079019467700702018316710151735514346992710581528903449248033028279299266880440074016743827058567976055968667175709975779969332180666989061105551601556547262585777374150955000867977780806299820225117631360448832049391815692583804515006539102828959701667453473883480566090282108465816726474389947538042097292487613977758718579788452239930073191218564437734398850134419269018060495426363023549150868337905381759387656652039113787674185800784813241317101594519223024460639420018266452795459602034915944001021822026992436169762071826616422474670944899044672720472651519099213705667652160583560636282236990734798104150522170483094529352418960559807222074376235450396045559221628520939025867359175701263933579534199009057774389793337312065551185686163093315768908169867892754223472225213385346583685826647540364579989315740070006366857512643393089742884055116884050163215410803924040645467956826080304192154591993696525558096896611882159375340113322701062527849028123688191295883794367235059048934205991609087913323496554249277797904955638337198812113957018001598786768028330126554810329054204659707034757738137442165420898385554738034689407998886384694374693120033088846823483577649139969547160426257681606689362583994163474203297837997565203254029018845872054692673881268707190794571227213154768782593222172484890245574151858026829209869436579840478986575823393891158200239009564336883507665293407438002425403031114486718621556141333737042957246327990418366060002458161022686967848431744310322190740774815298336523106293017950009163706) (10307077426334616371666122876872629335862817080781345562236743016270274307905108220098240446283888586473457407584800087330697088819842987521032279364342307659395038214679357889015749917396272084187608373926708279802015699346905377768930805134997504758582491055805768446949437840190275244312388572363490057522799636726281321510639417533321308850055519646364906130255353422528048056003243055310333557950547105859281410272007483496329564868778072735674353521196882968380058371123087950882562967042633139139144889602344708178933872865520504248791592800953083453278769411166763684589585935298424855667908333944924684106206224767365110963609018580545292161727707143791076334656006809177964362349222515787540520215294231620013455733938192529280397511214364601852244061367861979975114910117060113595402879628796156824115085757976592816106456776129920937345436993928308170018181792384857807771022843926608973302185958256067104764435978665305452985032054430844953940213182648409017721312888101126089614499328075027428471832908647253041513612151038925681196362837272782593627625943210195641576639575667016003308338315447667079446740150066865920867866397560061988394081139544762767949482541096326171715890350718664077056655991808595699315455200129893412013788534288872771009964607251157320390809688605987098486183135242037902779997607207461328162325230327745272942802499108437519754233864824517824283389771548111092980529399879232316486660318761450150737728437807318440363236229568227907817062881961601947094045269494889108149785133823820123965734458213877797031954798368753103483805077573306252533601752410872761877385411264749350380787075090666620831743526200174423913322474077282699064477054043009685529144621374948292472150774265646429053382820457552955633711052565080049596937508033849414101192804744873470142870971117497447710514134198782939876145203171859010102862220198100588807721699988065138420137290755393840839982003926566260922657068090924145198132915296) (19230638283876571369645051831360434030680721356829327925056356716714423880949884809354307579198763195926190370007646720758924085745435549717613834216445278865643815119677835765826297922550063184467282429834521720741991444528835612090184636657426115751182290136109564410266553062456036688416776558895010970043291056989184999747975928855595519764722046454508516115645510530802303917044064219995522205501167079349544581170186627646848118776190447817995065359249028834395819592164811042451134248188861872597832394707646058538821293715073874980442659647263337835988545710303011323984685971156561315650172534157709925864088316620174975259424136719274706437501202993869357405480586890149657245900988214148658301798938435599371509333720962153953558270587692274454022880797277817974852186747650200461163825813691497470823471121813429984845379424713225389068385564933547784858517729865864857063237845227074841376731648282182111802528483172642890099566835665912019201784001350288480054242172082598994415890532517053406326729895179861367357424906289881417810902009234245336500681314491234618881330123602815384519444291980153008524103717035163978726954451488703139805318321344845447022139547091376688300820588563666580116507992009824) (26909964399346689920428387861303236284620569277942067420068510424691717420470587625351584703294924478316828203674443621465941689420423489238637452653630746773224870827727646986389085939105910983616132908177000732738093708480399409298851000490436518730032562469820159656030517240607330500990176401451418371556031123984986779110019318065030142464143759261316950765816732995514582874553730905978226317169101385190134189443339148108373928056365698097213602004685308085419503719859130859520)

  have band1_divisor {d x : ℤ} (hn : d∣(P:ℤ)) (hx : d∣x-r) : d^2∣value band1 x :=
    basis_dvd2 hn hx _ _ _ _ _

  let band2 : List ℤ := coefficients2 (P:ℤ) r
    (1972276665234622270023892487046557510319887905815039006212350563213207475633455349268677767776906929583042782754600721153999335227449858324952094415395076927297565373506003397978586408377815553277744991937959769499968650446063653893096989670414319838577737437754841820656066832965956399077994000116434526402471749793585426742310371432211125717843668068384643496944301413322588243331301262602039730516565618242336113676586441312499737176793059079891440523989713403250238990559530552560379798566408380895630447675828548506309651916588218420029104541949033326279843596230302429837742572101040394228227586182694266601083081727907713816951668744990297706911492097921565047559662064612426629808724011476260788644776598030784203111397314773561986323637607970118068453748451373038912665214687543907102696482621701880195164580301429229841) (96218332411395479083065558385955834660416887945546789225165671593007129293579925066556217317136047609308766334209951271978372160299234551452189846172909581545748483292478974532805927586263931224097213881708037827601998502171509896706790790102666394225522117098638671310356519765972436223471276608563535663347732862441446034827313042216905117597208724938716379634427729710628947491003417990597283888427778576318699589190747669663677889688836360158215393287984220289032471621171880205928169129972492358523203239631340093813415652135316329777764517519732850743216414601006810187524485678271951113520643511061493185090480428060321175624159677535585562972823349119177902138433833212288393578750792960936518047914563790006893132697898229943374823283419269816785982784679268435821253043960609299330076345297305696037394840197580332354326924170095863909285309468915906023110622825192865184874991077419074047076294613311133689435319663403669516156024068130474469676033966236202528678161275933529606898677084342438602433360531511016376723002567165551376523309429449228309382038553479796872737054056558103581976722312482015854492550509811101102641938162914993074090469404933292) (880134585250537304084667252880225978789824658127778626959889048551585110586570721811758841330441343664502418097016656906363060621079012367044648345664551362620434907426103815213199439707798641010178741422002372734325232238876979490842255885654738002897471896624283447046685881675111676382534080788731479302110403140593247392957479375241906097247519489016620374342631842064083504920738947790262746197898689666685338597625120577776309830876964548599869676576086453560131399356134400164257402104601220336246972505857302266618316341322098835532954559078864011357064042147633202748772643578893020795971603692190046399441550900270174646522925567285905737119240963260113871293693735437681081456356287790705149262909221707395074319771647970692335393814686110469993854525899349763975667755659163325824315912483700094749227187123555937130518964850080823661717264947407374494524088024974502414438879670051521846425427345372403178930246928989428162630626737059859102388412001510064253057715029175276008527961280651502965852967406655580758805780020951119219875108953741403882514431115632454698306748638760229973064396981173914000055425062594042457229193020008371860500417077491789989147360467637854608135235547041140281073608899139785366305080881996752878588974338929775568511495976896614598466002446196505073542748322174486989321446042850974386958421924919394738658433659004440612547559961234211758769535632778781442549321237224660109945931398712300134302359198066431770314732994351491572665020151293043210000198828) (1642128912977598834081627175639197531730812038297344885676706252997865235290354237527137432668499678450846591626945115192579935539821235183489830821558389243753928119848755199045074332521924285323975569034631674729712472498001247850011995149193266129536527143440811728222166900877965866739773397515046935405716953388512599868305955290278305852848842957656401471198960173957025814321212924519953933440296359475071226735153934949813405603378727797168337003139986785633264972313594595248872268328693257256259702092450960547392590016630567487294651490185686008644678953943594223411211389665395285340108867121421946816209116117132062753089257395842262200052203275665317942231389654769400196989890345211401495933585972292961859489584822084164266485455083820196268541760061440) (2297876437331500847296504065930916)

  have band2_divisor {d x : ℤ} (hn : d∣(P:ℤ)) (hx : d∣x-r) : d^2∣value band2 x :=
    basis_dvd2 hn hx _ _ _ _ _

  let band3 : List ℤ := coefficients3 (P:ℤ) r
    (3149661411112009870553970407960739081118735419707599569352006285094003947369432624807155266759109811189384502992952362042891630491528597260074366238096036090747698621688585919278574912302405740665193704308216795522537030927191407200561827398444940261259124464571552839406194490595270479859081209329624305112440659398785992530305529018726423874467903037507400339609422536588433046981891124747840887950605067660484016194141784574391935928876101709464332210109801472312876964599712688905030397315987697607747434082160598713549715288297710234628524297662917151158109219109510590907104221685165906300152928090266376612540056705352282745851955371346652388090531188732256808355708426696570805916140229755687384506219561339601866444834370445824935808874610845836932073818590332126862835816489633374252122231097813844169091465748566291610936419324334060804076021761) (192071917431566859222562384679363575127826221141944861308436888317927327564827299198556063206508955011473280532288217905152804791979148620252692278775988589375095790380624104897432658796923081557145100698855886868612530090335086604042223637817121450487307706696358425913324551386021194145665736904633334540640209956802305458244769358120880039357934749998207676861150029549896323186972105672327557274976751400604032044852338289578989709669022289522382200743420836780631302984814106896083427307192753284843996129049084724903466812251178107864726900178878430988800060808388742911205008343891000750226150644453015808006925910422086480019641796147998497298912806330577336033676665950713340422283834388906399025663723631744453267825216716195307316523086144952226421236657096012722632531902456853176914437557822257799893942807326914846093658726705741693743168044960850861955595904383452394567540335834580849286707767269879199890414202349366820631755334956591383476792572588063752545853555571973207010482832361953961673822531781244045405883893085858102994782814590125817771501408301459068389516066633417336801384347330733123788232022466310926008735758549388326564852256716092524787604487323885312499716) (4685153945206293591412753408152116240322097694192348948156097726134758250324500375249819456002064274157099967290360703131758540916083667775966814805248349471516052243931532506858698713587261814592118005372061741466663378649384064901888548617671862878220494689824718116204665182981663796635816851008135521276439369257084504399485974995215987293792069996070866384811211993818057123925546246769544474771843443173132484525736357009631652442926412282173689947360773738706405243909994224172995168370601935651841957979694061507574712229450569710692416652014111449576836464660088391629606753462111497812730498190906150915031391294583136527009331680434954704024329737021482125914778733880841824000032256697255901699538945038971718687577760503150924909748748504100173714936015683039412937017259451469139754188292377533775687190895972833390104378140999689498998684202935906863784062080357700251667577855844693572822924199738766873856405950702498162152364633404437125201297722159445905408331077819545711258755089806884039210581510529101039094290731412851554006058991827002938690300275018661688915364633509147151944084408913205218767241980270496042642196559154049620816382757198065111070702674966319637082149339415973221453575652250415997383620828517502124588214865232504862897803837537631124241393590147207578337871883580940914136685020640247843463885957744146729186769347090694644892885053936783778729630003473140943037814884294313486880322301387197525857789218758763162934434020991862602016427821210417014259330646404108508062101089764802568) (34285075794231422019754307018351717304516384468531657117677992326559956173288156299655527492338567192271298736605037057653547085316767622162639452942667514532978554465238432453446620417930945899878510440940438727458417627373401604455178257201937924958776630251949691225620648500891582638250838641982293595644762247448774758457466226410504536883597949361339888027649500869403306861867683845204131766148681073613695712883784279435790170425332823121908967861122198890391513724809769733969864357713007719802233840355830267436902778880734957959973525610772764669154845789373770813747420290894134838286503082202141372373077040907784887375365704609069082238194729058065278426741128041113737692252375032024842570279664180448877699834642076582230147564518139421689556043251631690953794434076332453882503758895913101846384998128966362102388374866442969601294273338629954462164241450592333369339330775488330889556983881670164354725531640304244123489274805808469602481130850105018445826137004230258094430270110008219055949685668821226493397643576020381662063472941845500249905810966233430023523918226801468195109227378245313023068428750563118878719612188773583979834468587124005769485183220880489408442516006649109957568055919390387478825412765357594607120745641772240442001035775399646104671102587043935297113473237469276337251432406876682099028064803799453620043414347541405879213968949178602928038072525435266654838752699936786272410478873509707702427237261501257552188741559117987383831973028790136336049785593311138896314303798856539494145839987635785298964989169204146128434307965245020061519524694978975857517131320076041909079571819426740451836096659802443659452032052339214420509631038355765757106031911841340411422714792499748472731138458886511530010892406975853639640031024886075016011112194778319558476710759689497734560875836816738463122582378343654533922184148938756) (47976055471086938007239036967345547723889746579143464026085985276157607715263133523590753608813600653029395925939372652513200813036908313636835567932458081178699038459341485116337298255560267857312026163200240683331621188904965587069432026600977620856149510458513935921553172864309011877956363565744191064361388516274318426414318705576122498633226618972205769258783992573777444914932568522209712618345411406495351039805163707302408062786931693926098901639260465446260962218357766967004481519596098280794284641991826725523957637903444931557709997563769217927771180507045564397665695796552790882044005607673477353123406278139373418124627835645525752118472319349731275120972734282206104408952402331261552126321860735352451684299232099922848752722085584121262247810803550817787025784663933209252763911438640444305920481077963274057087564812290086383620566580093438872861626008423902136139454405184300913458109246901094915524039029356335094579712818892584765714187405892436879047081166471621416069628719941906397353310827141537386250482751534928845453461095336868408055237329782668237926562619646586870825715263343921673687273333726945284) (44756148173215354019150599148797396362930968824344886818738734280025694050263328218582611609280616605827153206598903043164313248226538850524005397683270896746677443644278007153638884875547413155301071917612820180156973071845396142168262462090700361309654758274855171135157690048262267879172271961118901493187764325999661037702503743808208150057971074329409902513613481193208266654135247504471736320)

  have band3_divisor {d x : ℤ} (hn : d∣(P:ℤ)) (hx : d∣x-r) : d^3∣value band3 x :=
    basis_dvd3 hn hx _ _ _ _ _ _
  obtain ⟨x,hx⟩ := hcong
  have peq : p=F*x+1 := by omega
  have xpositive : 1≤x := by
    by_contra! bad
    have : x=0 := by omega
    simp [this] at peq
    omega
  have chain : (P:ℤ)=(F:ℤ)*r+1 := by decide +kernel
  have pchain : (p:ℤ)=(F:ℤ)*(x:ℤ)+1 := by exact_mod_cast peq
  have hzn : (p:ℤ)∣(P:ℤ) := Int.natCast_dvd_natCast.mpr hdiv
  have hzr : (p:ℤ)∣(x:ℤ)-r := by
    have eq : (x:ℤ)-r = x*(P:ℤ)-r*(p:ℤ) := by rw [chain,pchain]; ring
    rw [eq]
    exact dvd_sub (dvd_mul_of_dvd_right hzn _) (dvd_mul_left ..)
  have xmax : x≤5412654313189379551200654973961359541312659198956662188903734055047106178619118568848005433021893706782595984495506249421445923309889193512825834032197170020505574654674517834574444553590686854630783 := by
    by_contra! h
    have ub : F*(5412654313189379551200654973961359541312659198956662188903734055047106178619118568848005433021893706782595984495506249421445923309889193512825834032197170020505574654674517834574444553590686854630783+1)+1 ≤ p := by rw [peq]; exact Nat.add_le_add_right (Nat.mul_le_mul_left F h) _
    have bad := (Nat.mul_le_mul ub ub).trans hsmall
    exact (by decide +kernel : ¬ ((F*(5412654313189379551200654973961359541312659198956662188903734055047106178619118568848005433021893706782595984495506249421445923309889193512825834032197170020505574654674517834574444553590686854630783+1)+1)*(F*(5412654313189379551200654973961359541312659198956662188903734055047106178619118568848005433021893706782595984495506249421445923309889193512825834032197170020505574654674517834574444553590686854630783+1)+1) ≤ P)) bad
  by_cases h0 : x≤818330371381210569
  · exact forbidden band1 xpositive h0 peq (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (band1_divisor hzn hzr)
  by_cases h1 : x≤669664596724910015324358169548675307
  · exact forbidden band1 (by omega : 818330371381210570≤x) h1 peq (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (band1_divisor hzn hzr)
  by_cases h2 : x≤548006878138744220264779766204567348752523246318073861
  · exact forbidden band1 (by omega : 669664596724910015324358169548675308≤x) h2 peq (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (band1_divisor hzn hzr)
  by_cases h3 : x≤448450174676470820268500961043873989500988270977881345217090895990156561
  · exact forbidden band1 (by omega : 548006878138744220264779766204567348752523246318073862≤x) h3 peq (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (band1_divisor hzn hzr)
  by_cases h4 : x≤115792089237316195423570985008687907853269984665640564039457584007913129639936
  · exact forbidden band1 (by omega : 448450174676470820268500961043873989500988270977881345217090895990156562≤x) h4 peq (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (band1_divisor hzn hzr)
  by_cases h5 : x≤268897487317060960399954105923306915071827807991276916466327863286894539773893761707634055826
  · exact forbidden band2 (by omega : 115792089237316195423570985008687907853269984665640564039457584007913129639936≤x) h5 peq (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (band2_divisor hzn hzr)
  by_cases h6 : x≤2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576
  · exact forbidden band2 (by omega : 268897487317060960399954105923306915071827807991276916466327863286894539773893761707634055827≤x) h6 peq (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (band2_divisor hzn hzr)
  by_cases h7 : x≤460248057016359366416016635357536114197259704448371723387426608220663055030010440222130467311675969669576753
  · exact forbidden band3 (by omega : 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576≤x) h7 peq (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (band3_divisor hzn hzr)
  by_cases h8 : x≤4604389105159977714776826834156334232337351198575371192016800582335418717764710469845811747306233791562957511002297667740555178340335918853703
  · exact forbidden band3 (by omega : 460248057016359366416016635357536114197259704448371723387426608220663055030010440222130467311675969669576754≤x) h8 peq (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (band3_divisor hzn hzr)
  exact forbidden band3 (by omega : 4604389105159977714776826834156334232337351198575371192016800582335418717764710469845811747306233791562957511002297667740555178340335918853704≤x) xmax peq (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (band3_divisor hzn hzr)


/-
# Stronger exponent bounds in five unitary-perfect cases of Erdős 1052

Let v be the exponent of the repeated prime w in n. KevinBigham and
The HOMIES BOARD give starting divisors of v in their nine-prime branch:
256, 512, 64, 32 and 512 for w = 15619, 16651, 17029, 17839 and 18121.
See https://github.com/lefttosolve2/open-math-agents/pull/110002.

The theorem below takes those starting divisibilities as explicit assumptions.
It increases the respective divisors to 512, 2048, 16384, 2048 and 16384.
The new step in four cases finds two coprime factors congruent to 2 modulo 3
in w^d+1. The support condition would require both to contain the same prime.
For w = 15619 a forced simple prime instead forces the forbidden prime 2143.
FactorDB lists the integer factors used for several of these steps. Their
divisibility and all required coprimality or primality facts are kernel-checked.

Daniel Zagaynov, with OpenAI Codex.
-/

namespace Erdos1052CaseLifts

private theorem prime_factor_two_mod_three (m : ℕ) (hm : m % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ∣ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    by_cases hr : p % 3 = 2
    · exact ⟨p,hp,hr,hd⟩
    obtain ⟨u,hu⟩ := hd
    have hmu : (p % 3 * (u % 3)) % 3 = 2 := by rwa [hu, Nat.mul_mod] at hm
    have hr1 : p % 3 = 1 := by
      by_contra hn
      have hz : p % 3 = 0 := by omega
      simp [hz] at hmu
    have hu2 : u % 3 = 2 := by simpa [hr1] using hmu
    have hlt : u < m := by
      rw [hu]
      exact lt_mul_of_one_lt_left (show 0 < u by omega) hp.one_lt
    obtain ⟨q,hq,hqr,hqd⟩ := ih u hlt hu2
    exact ⟨q,hq,hqr,hu ▸ dvd_mul_of_dvd_right hqd p⟩

private theorem force_prime {n p q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (h2 : ¬ q ∣ 2)
    (hd : q ∣ p ^ n.factorization p + 1) : q ∣ n := by
  obtain ⟨hn, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'] at hsum
  have h : 1 + p ^ n.factorization p ∣ 2*n := by
    rw [← hsum]
    exact Finset.dvd_prod_of_mem _ hp
  rw [add_comm] at hd
  exact (hq.dvd_mul.mp (hd.trans h)).resolve_left h2

private theorem lift_power {n w d q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hw : w ∈ n.primeFactors) (hq : q.Prime) (h2 : ¬ q ∣ 2)
    (hd : q ∣ w^d + 1) (hno : ¬ q ∣ n) (hm : d ∣ n.factorization w) :
    (2*d) ∣ n.factorization w := by
  obtain ⟨t,ht⟩ := hm
  by_cases he : Even t
  · obtain ⟨x,hx⟩ := he
    exact ⟨x, by rw [ht,hx]; ring⟩
  · have hodd : Odd t := by simpa using he
    have hs := hodd.nat_add_dvd_pow_add_pow (w^d) 1
    simp only [one_pow, ← pow_mul, ← ht] at hs
    exact (hno (force_prime hu hw hq h2 (hd.trans hs))).elim


private theorem exclude_pair {n w d z : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (wmem : w∈n.primeFactors)
    (unique : ∀ q, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q=z)
    (base : d∣n.factorization w) (a b : ℕ)
    (ha : a∣w^d+1) (hb : b∣w^d+1) (ha3 : a%3=2) (hb3 : b%3=2)
    (ha2 : ¬2∣a) (hb2 : ¬2∣b) (ha5 : ¬5∣a) (hb5 : ¬5∣b)
    (hab : a.Coprime b) : (2*d)∣n.factorization w := by
  obtain ⟨t,ht⟩ := base
  by_cases even : Even t
  · obtain ⟨k,hk⟩ := even
    exact ⟨k, by rw [ht,hk]; ring⟩
  exfalso
  have odd : Odd t := by simpa using even
  have lift := odd.nat_add_dvd_pow_add_pow (w^d) 1
  simp only [one_pow, ←pow_mul, ←ht] at lift
  have shared (m : ℕ) (h3 : m%3=2) (h2 : ¬2∣m) (h5 : ¬5∣m)
      (hm : m∣w^d+1) : z.Prime ∧ z∣m := by
    obtain ⟨q,hq,hr,hd⟩ := prime_factor_two_mod_three m h3
    have ne2 : q≠2 := fun he => h2 (he ▸ hd)
    have ne5 : q≠5 := fun he => h5 (he ▸ hd)
    have hq2 := fun (h : q∣2) => ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    have eq := unique q hq ne2 ne5 hr (force_prime hu wmem hq hq2 (hd.trans (hm.trans lift)))
    exact eq ▸ ⟨hq,hd⟩
  obtain ⟨hp, d1⟩ := shared a ha3 ha2 ha5 ha
  obtain ⟨_, d2⟩ := shared b hb3 hb2 hb5 hb
  exact hp.not_dvd_one (by simpa only [hab.gcd_eq_one] using Nat.dvd_gcd d1 d2)

private theorem prime_999207862273 : Nat.Prime 999207862273 := by
  refine lucas_primality 999207862273 (5 : ZMod 999207862273) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 999207862273 - 1 = [2^17, 3^2, 19^1, 109^1, 409^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)] <;>
    reduce_mod_char <;> decide

private theorem prime_40857913267411969 : Nat.Prime 40857913267411969 := by
  refine lucas_primality 40857913267411969 (17 : ZMod 40857913267411969) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 40857913267411969 - 1 = [2^10, 3^4, 7^1, 13^1, 139^1, 4111^1, 9473^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)] <;>
    reduce_mod_char <;> decide

set_option maxHeartbeats 1000000 in
theorem strengthened_exponents {n z w : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ q, q∈({3967,z,w} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hz : 2097153≤z) (hz3 : z%3=2)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2224 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (oddEx : ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n →
      q∈({3967,z,w} : Finset ℕ))
    (hw : w∈({15619,16651,17029,17839,18121} : Finset ℕ))
    (baseline : (if w=15619 then 256 else if w=17029 then 64 else if w=17839 then 32 else 512) ∣ n.factorization w) :
    (if w=15619 then 512 else if w=16651 then 2048 else if w=17839 then 2048 else 16384) ∣ n.factorization w := by
  have wmem : w∈n.primeFactors := by
    obtain ⟨hp,_,hd⟩ := (supp w).mp (by simp)
    exact Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self _ (by decide : 2≠0)).trans hd,hu.2.ne'⟩
  have wrange : w<19000 ∧ w%3=1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    constructor <;> omega
  have unique (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h5 : q≠5)
      (hr : q%3=2) (hd : q∣n) : q=z := by
    have exc := oddEx q hq h2 h5 hr hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at exc
    omega
  have bounded (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h5 : q≠5)
      (hr : q%3=2) (hlt : q<2097153) : ¬q∣n := by
    intro hd
    have := unique q hq h2 h5 hr hd
    omega
  have successor (p q : ℕ) (hp : p.Prime) (hp3 : p%3=1) (large : 19000<p)
      (hq : q.Prime) (hq2 : ¬q∣2) (hd : q∣p+1) (no : ¬q∣n) : ¬p∣n := by
    intro h
    have hp1 := hp.factorization_pos_of_dvd hu.2.ne' h
    have hi : ¬2≤n.factorization p := by
      intro h2
      have exc := (supp p).mpr ⟨hp, by omega, (hp.pow_dvd_iff_le_factorization hu.2.ne').mpr h2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at exc
      omega
    have he : n.factorization p=1 := by omega
    apply no
    exact force_prime hu (Nat.mem_primeFactors.mpr ⟨hp,h,hu.2.ne'⟩) hq hq2 (by simpa [he] using hd)

  have forbidden (p : ℕ) (hp : p.Prime) (lt : p<2224)
      (out : p∉({2,3,5,7,19,31,223,607} : Finset ℕ)) : ¬p∣n := by
    intro h
    exact out (by simpa only [Finset.mem_insert, Finset.mem_singleton] using small p hp h lt)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · change 256∣n.factorization 15619 at baseline
    have h512 : 512∣n.factorization 15619 := by
      exact lift_power (d:=256) hu wmem (q:=999207862273) prime_999207862273
        (by decide) (by decide +kernel) (successor 999207862273 2143 prime_999207862273 (by decide) (by decide) (by norm_num1) (by decide) (by decide +kernel) (forbidden 2143 (by norm_num1) (by decide) (by decide))) baseline
    exact h512
  · change 512∣n.factorization 16651 at baseline
    have h1024 : 1024∣n.factorization 16651 := by
      let b : ℕ := (16651^512+1)/(2*10448450561)
      exact exclude_pair hu wmem unique baseline 10448450561 b
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
        (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    have h2048 : 2048∣n.factorization 16651 := by
      exact lift_power (d:=1024) hu wmem (q:=40961) (by norm_num1)
        (by decide) (by decide +kernel) (bounded 40961 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h1024
    exact h2048
  · change 64∣n.factorization 17029 at baseline
    have h128 : 128∣n.factorization 17029 := by
      let b : ℕ := (17029^64+1)/(2*4542600901889)
      exact exclude_pair hu wmem unique baseline 4542600901889 b
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
        (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    have h256 : 256∣n.factorization 17029 := by
      exact lift_power (d:=128) hu wmem (q:=769) (by norm_num1)
        (by decide) (by decide +kernel) (forbidden 769 (by norm_num1) (by decide) (by decide)) h128
    have h512 : 512∣n.factorization 17029 := by
      exact lift_power (d:=256) hu wmem (q:=80897) (by norm_num1)
        (by decide) (by decide +kernel) (bounded 80897 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h256
    have h1024 : 1024∣n.factorization 17029 := by
      exact lift_power (d:=512) hu wmem (q:=19457) (by norm_num1)
        (by decide) (by decide +kernel) (bounded 19457 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h512
    have h2048 : 2048∣n.factorization 17029 := by
      exact lift_power (d:=1024) hu wmem (q:=79873) (by norm_num1)
        (by decide) (by decide +kernel) (successor 79873 39937 (by norm_num1) (by decide) (by decide) (by norm_num1) (by decide) (by decide +kernel) (successor 39937 1051 (by norm_num1) (by decide) (by decide) (by norm_num1) (by decide) (by decide +kernel) (forbidden 1051 (by norm_num1) (by decide) (by decide)))) h1024
    have h4096 : 4096∣n.factorization 17029 := by
      exact lift_power (d:=2048) hu wmem (q:=974849) (by norm_num1)
        (by decide) (by decide +kernel) (bounded 974849 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h2048
    have h8192 : 8192∣n.factorization 17029 := by
      exact lift_power (d:=4096) hu wmem (q:=114689) (by norm_num1)
        (by decide) (by decide +kernel) (bounded 114689 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h4096
    have h16384 : 16384∣n.factorization 17029 := by
      exact lift_power (d:=8192) hu wmem (q:=557057) (by norm_num1)
        (by decide) (by decide +kernel) (bounded 557057 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h8192
    exact h16384
  · change 32∣n.factorization 17839 at baseline
    have h64 : 64∣n.factorization 17839 := by
      let b : ℕ := (17839^32+1)/(2*125337857450329003278177820626914710105600605932583550337)
      exact exclude_pair hu wmem unique baseline 125337857450329003278177820626914710105600605932583550337 b
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
        (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    have h128 : 128∣n.factorization 17839 := by
      exact lift_power (d:=64) hu wmem (q:=1153) (by norm_num1)
        (by decide) (by decide +kernel) (forbidden 1153 (by norm_num1) (by decide) (by decide)) h64
    have h256 : 256∣n.factorization 17839 := by
      exact lift_power (d:=128) hu wmem (q:=257) (by norm_num1)
        (by decide) (by decide +kernel) (forbidden 257 (by norm_num1) (by decide) (by decide)) h128
    have h512 : 512∣n.factorization 17839 := by
      exact lift_power (d:=256) hu wmem (q:=40857913267411969) prime_40857913267411969
        (by decide) (by decide +kernel) (successor 40857913267411969 409 prime_40857913267411969 (by decide) (by decide) (by norm_num1) (by decide) (by decide +kernel) (forbidden 409 (by norm_num1) (by decide) (by decide))) h256
    have h1024 : 1024∣n.factorization 17839 := by
      exact lift_power (d:=512) hu wmem (q:=59393) (by norm_num1)
        (by decide) (by decide +kernel) (bounded 59393 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h512
    have h2048 : 2048∣n.factorization 17839 := by
      let b : ℕ := (17839^1024+1)/(2*43126743041)
      exact exclude_pair hu wmem unique h1024 43126743041 b
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
        (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    exact h2048
  · change 512∣n.factorization 18121 at baseline
    have h1024 : 1024∣n.factorization 18121 := by
      let b : ℕ := (18121^512+1)/(2*14497735784298497)
      exact exclude_pair hu wmem unique baseline 14497735784298497 b
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
        (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    have h2048 : 2048∣n.factorization 18121 := by
      exact lift_power (d:=1024) hu wmem (q:=65537) (by norm_num1)
        (by decide) (by decide +kernel) (bounded 65537 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h1024
    have h4096 : 4096∣n.factorization 18121 := by
      exact lift_power (d:=2048) hu wmem (q:=40961) (by norm_num1)
        (by decide) (by decide +kernel) (bounded 40961 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h2048
    have h8192 : 8192∣n.factorization 18121 := by
      exact lift_power (d:=4096) hu wmem (q:=188417) (by norm_num1)
        (by decide) (by decide +kernel) (bounded 188417 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h4096
    have h16384 : 16384∣n.factorization 18121 := by
      exact lift_power (d:=8192) hu wmem (q:=147457) (by norm_num1)
        (by decide) (by decide +kernel) (successor 147457 17 (by norm_num1) (by decide) (by decide) (by norm_num1) (by decide) (by decide +kernel) (forbidden 17 (by norm_num1) (by decide) (by decide))) h8192
    exact h16384

end Erdos1052CaseLifts



/- In the large-valuation branch, the actual prime divisors of a unitary
perfect number force a contradiction if the exponent of 15391 is an odd
multiple of 256. The only arithmetic hypothesis verified outside Lean is the
primality of (15391^256+1)/2. The source and lifting lemmas are shared with
the earlier valuation argument in official PR 133815. -/

namespace Erdos1052SixExponentsLast

private theorem force_prime {n p q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (h2 : ¬ q ∣ 2)
    (hd : q ∣ p ^ n.factorization p + 1) : q ∣ n := by
  obtain ⟨hn, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'] at hsum
  have h : 1 + p ^ n.factorization p ∣ 2*n := by
    rw [← hsum]
    exact Finset.dvd_prod_of_mem _ hp
  rw [add_comm] at hd
  exact (hq.dvd_mul.mp (hd.trans h)).resolve_left h2

private theorem lift_power {n w d q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hw : w ∈ n.primeFactors) (hq : q.Prime) (h2 : ¬ q ∣ 2)
    (hd : q ∣ w^d + 1) (hno : ¬ q ∣ n) (hm : d ∣ n.factorization w) :
    (2*d) ∣ n.factorization w := by
  obtain ⟨t,ht⟩ := hm
  by_cases he : Even t
  · obtain ⟨x,hx⟩ := he
    exact ⟨x, by rw [ht,hx]; ring⟩
  · have hodd : Odd t := by simpa using he
    have hs := hodd.nat_add_dvd_pow_add_pow (w^d) 1
    simp only [one_pow, ← pow_mul, ← ht] at hs
    exact (hno (force_prime hu hw hq h2 (hd.trans hs))).elim


private theorem prime_23810517733 : Nat.Prime 23810517733 := by
  refine lucas_primality 23810517733 (2 : ZMod 23810517733) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 23810517733 - 1 = [2^2, 3^1, 1499^1, 1323689^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)] <;>
    reduce_mod_char <;> decide

private theorem prime_11905258867 : Nat.Prime 11905258867 := by
  refine lucas_primality 11905258867 (2 : ZMod 11905258867) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 11905258867 - 1 = [2^1, 3^1, 1499^1, 1323689^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)] <;>
    reduce_mod_char <;> decide

/-- A primality certificate for the 1072-digit odd part gives the 512 divisor
of the exponent of 15391. Both shorter prime certificates are verified above. -/
theorem multiple_512_of_prime {n z : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ q, q ∈ ({3967,z,15391} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hz3 : z % 3 = 2)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hm : 256 ∣ n.factorization 15391) (hP : Nat.Prime ((15391^256+1)/2)) :
    512 ∣ n.factorization 15391 := by
  let P : ℕ := (15391^256+1)/2
  have step {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : p ∣ n)
      (large : 15391 < p) (mod3 : p % 3 = 1) (oddq : ¬ q ∣ 2) (next : q ∣ p+1) : q ∣ n := by
    have simple : n.factorization p = 1 := by
      have pos := hp.factorization_pos_of_dvd hu.2.ne' hd
      by_contra bad
      have hsq := (hp.pow_dvd_iff_le_factorization hu.2.ne').mpr (by omega : 2 ≤ n.factorization p)
      have hs := (supp p).mpr ⟨hp,by omega,hsq⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> omega
    exact force_prime hu (Nat.mem_primeFactors.mpr ⟨hp,hd,hu.2.ne'⟩) hq oddq
      (by simpa only [simple,pow_one] using next)
  have notP : ¬ P ∣ n := by
    intro pd
    have d1 := step (p:=P) (q:=23810517733) hP prime_23810517733 pd
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    have d2 := step (q:=11905258867) prime_23810517733 prime_11905258867 d1
      (by decide) (by decide) (by decide) (by decide)
    have d3 := step (q:=1321) prime_11905258867 (by norm_num1) d2
      (by decide) (by decide) (by decide) (by decide)
    have hbad := small 1321 (by norm_num1) d3 (by decide)
    omega
  obtain ⟨hp,_,sq⟩ := (supp 15391).mp (by simp)
  have hd := (dvd_pow_self 15391 (by decide : 2 ≠ 0)).trans sq
  exact lift_power hu (Nat.mem_primeFactors.mpr ⟨hp,hd,hu.2.ne'⟩) hP
    (by decide +kernel) (by decide +kernel) notP hm

end Erdos1052SixExponentsLast


namespace Erdos1052CertifiedExponents

/-- Extend the earlier casewise divisors by excluding odd multiples at the next powers of two. -/
private theorem extend_prior {n z w : ℕ} (primeP : Nat.Prime ((15391^256 + 1)/2))
    (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ q, q ∈ ({3967,z,w} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hz : 2097153 ≤ z) (hz3 : z % 3 = 2)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (res : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ ({3967,z,w} : Finset ℕ))
    (hw : w ∈ ({15391,15619,16651,17029,17839,18121} : Finset ℕ))
    (old : (if w=15391 ∨ w=15619 then 256 else if w=16651 ∨ w=18121 then 512
      else if w=17029 then 64 else 32) ∣ n.factorization w) :
    (if w=15391 ∨ w=15619 then 512 else if w=16651 ∨ w=17839 then 2048 else 16384)
      ∣ n.factorization w := by
  by_cases first : w=15391
  · subst w
    exact Erdos1052SixExponentsLast.multiple_512_of_prime hu supp hz3 small old primeP
  have five : w ∈ ({15619,16651,17029,17839,18121} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    exact hw.resolve_left first
  have oldFive : (if w=15619 then 256 else if w=17029 then 64 else if w=17839 then 32 else 512)
      ∣ n.factorization w := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at five
    rcases five with rfl|rfl|rfl|rfl|rfl <;> exact old
  have strong := Erdos1052CaseLifts.strengthened_exponents hu supp hz hz3 small res five oldFive
  simp only [Finset.mem_insert, Finset.mem_singleton] at five
  rcases five with rfl|rfl|rfl|rfl|rfl <;> exact strong

private theorem prime_of_small_factor_exclusion {P F : ℕ} (hP : 2 ≤ P)
    (order : ∀ q : ℕ, q.Prime → q ∣ P → F ∣ q-1)
    (exclude : ∀ q : ℕ, 1 < q → q ∣ P → q*q ≤ P → F ∣ q-1 → False) : P.Prime := by
  by_contra no
  let q := P.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ P := P.minFac_dvd
  have hsq : q*q ≤ P := by
    simpa only [q, pow_two] using Nat.minFac_sq_le_self (by omega : 0 < P) no
  exact exclude q hq.one_lt hd hsq (order q hq hd)

end Erdos1052CertifiedExponents

namespace Erdos1052CertifiedExponents

private theorem large_prime : Nat.Prime ((15391^256+1)/2) := by
  exact prime_of_small_factor_exclusion (F:=12196353344771400853643740536179764328161861969430942618665584447778930193855027071155508003978691718147999473343602295740903613410976511993760756518064626927476478748896387193107093621914545323418892359973155088719628761312459600490744108106292873386830826043699282304213370630003747824792125223449935221283754865925734946481908891054080) (by decide +kernel)
    (fun _ => Erdos1052UpgradeOrders.congruence) (fun _ => lattice_no_small_divisor)

end Erdos1052CertifiedExponents

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1_H2_R2

def H1 : Prop :=
  ∀ (n z w : ℕ) (S : Finset ℕ),
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q) →
    n.factorization 3967 % 2 = 1 → 7 ≤ n.factorization 3967 →
    64 ∣ padicValNat 2 n → 8191 ∣ n → 16381 ∣ n → 19423 ∣ n →
    S = {3967, z, w} → z % 3 = 2 → z ∣ 2 ^ padicValNat 2 n + 1 →
    2097153 ≤ z → 64 < padicValNat 2 n → w ≠ 16519 ∧ w ≠ 21031 ∧ w ≠ 22531

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q) →
    n.factorization 3967 % 2 = 1 → 7 ≤ n.factorization 3967 →
    (∀ d ∈ ({3, 5, 11, 13, 17, 23, 29, 31, 41, 47, 53, 137, 173, 193, 233, 281, 443, 491} : Finset ℕ),
      ¬ d ∣ n.factorization 3967) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) →
    64 ∣ padicValNat 2 n → padicValNat 2 n % 4096 ≠ 2048 → padicValNat 2 n % 8192 ≠ 4096 →
    S.card = 3 → 7933 ∣ n → 8191 ∣ n → 16381 ∣ n → 19423 ∣ n →
    n.factorization 7933 = 1 → n.factorization 8191 = 1 → n.factorization 16381 = 1 →
    n.factorization 19423 = 1 →
    (∃ z0 w : ℕ, S = {3967, z0, w} ∧ z0 % 3 = 2 ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
      Even (n.factorization z0) ∧ 2097153 ≤ z0 ∧
      w ∈ ({15391, 15619, 16651, 17029, 17839, 18121} : Finset ℕ) ∧
      (if w=15391 ∨ w=15619 then 512 else if w=16651 ∨ w=17839 then 2048 else 16384) ∣ n.factorization w) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1.H2 := by
  rintro h1 ⟨A, hbound⟩
  refine ⟨max A 64, ?_⟩
  intro n h hn S hS hcap h3 h5 h7 h19 h31 h223 h607 hin hsmall hres hodd hpow
    hforbid hnocross ha h4096 h8192 hcard h7933 h8191 h16381 h19423
    e7933 e8191 e16381 e19423 hw
  by_cases hlarge : 64 < padicValNat 2 n
  · obtain ⟨z, w, hs, hz3, hzd, he, hz, hm⟩ := hw
    obtain ⟨hn1, hn2, hn3⟩ := h1 n z w S h hS h3 h5 h7 h19 h31 h223 h607 hsmall hres hodd hpow
      ha h8191 h16381 h19423 hs hz3 hzd hz hlarge
    have hw6 : w ∈ ({15391,15619,16651,17029,17839,18121} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      simp only [hn1, hn2, hn3, or_false, false_or] at hm
      exact hm
    have support : ∀ q, q ∈ ({3967,z,w} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n := hs ▸ hS
    have residue : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
        q ∈ ({3967,z,w} : Finset ℕ) := fun q hq hq2 hq5 hm3 hqn => hs ▸ (hres q hq hq2 hq5 hm3 hqn).1
    have earlier := Erdos1052SixExponents.prior_six h support hz hz3 h19 hsmall residue hw6
    have bound := Erdos1052CertifiedExponents.extend_prior Erdos1052CertifiedExponents.large_prime h support hz hz3 hsmall residue hw6 earlier
    apply le_trans _ (le_max_left A 64)
    apply hbound n h hn S hS hcap h3 h5 h7 h19 h31 h223 h607 hin hsmall hres hodd hpow
      hforbid hnocross ha h4096 h8192 hcard h7933 h8191 h16381 h19423
      e7933 e8191 e16381 e19423
    exact ⟨z, w, hs, hz3, hzd, he, hz, hw6, bound⟩
  · exact le_trans (Nat.le_of_not_gt hlarge) (le_max_right A 64)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1_H2_R2
