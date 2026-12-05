import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2

/-!
# Prime and composite odd parts of the exceptional unitary factor

Write the contribution of the unique repeated odd prime as 1 + z^e.
For z in {11,17,19,23,41,53} the factor chains below exclude e = 8 mod 16
and e = 16 mod 32. Each chain supplies one ordinary prime twice. The
unitary balance and the rule forbidding a repeated supplier are due to the
authors of the imported reductions, including @adammcarter and @DPS0340.

Write e = 2^t u with u odd. Every odd prime q dividing 1 + z^e is simple
in n. The element z^u modulo q has order 2^(t+1), and the simple prime 5
already supplies 3, so q is 1 modulo 3 times 2^(t+1). The odd part of
1 + z^e is squarefree. If it is prime then u = 1. Otherwise it supplies
two distinct simple primes in this progression.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul S_sq five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- A shared rule for checking the forced prime chains of a fixed exceptional power.
An odd prime outside the repeated component has exactly one supplier and only once. -/
private theorem sieve_chain {n z k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (hz11 : 11 ≤ z) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (ha : padicValNat 2 n % 4 = 2) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h13 : 13 ∣ n)
    (certificate : ∀ P : Finset ℕ,
      (∀ q : ℕ, q.Prime → q ≠ 2 ∧ q ≠ z → q ∣ 1 + z^k → q ∈ P) →
      (∀ q p : ℕ, q.Prime → q ≠ 2 ∧ q ≠ z → p ∈ P → q ∣ p+1 → q ∈ P) →
      (∀ p ∈ P, p ≠ 5 → ¬ 3 ∣ p+1) →
      (∀ p ∈ P, p ≠ 13 ∧ z ≠ 13 → ¬ 7 ∣ p+1) →
      (∀ p ∈ P, ¬ 5 ∣ p+1) →
      (∀ q p : ℕ, q.Prime → q ≠ 2 ∧ q ≠ z → p ∈ P → ¬ q*q ∣ p+1) →
      (∀ q : ℕ, q.Prime → q ≠ 2 ∧ q ≠ z → ¬ q*q ∣ 1 + z^k) →
      False) :
    n.factorization z % (2*k) ≠ k := by
  intro he
  obtain ⟨hzn, simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by omega) simple
  obtain ⟨step, _, uniq, seed, _, sq, start, exuniq⟩ := facts hP (prime_dvd_prime_pow hz) E
  have hdiv := one_add_pow_dvd_of_odd_mul (z:=z) he
  have ha' : n.factorization 2 % 4 = 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have base (p : ℕ) (hp : p.Prime) (hpd : p ∣ n) (h2 : p ≠ 2) (hzz : p ≠ z) :
      p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr
      ⟨hp,hpd,hn.2.ne'⟩⟩, by simpa using hzz⟩
  apply certificate _
  · exact fun q hq hzz hd => start q hq hzz.1 (by simpa using hzz.2) (hd.trans hdiv)
  · exact fun q p hq hzz hp hd => step q hq hzz.1 (by simpa using hzz.2) p hp hd
  · intro p hp hne hd
    exact hne (uniq 3 (by norm_num) (by decide) (by simp; omega) p hp 5
      (base 5 (by norm_num) h5 (by decide) (by omega)) hd (by decide))
  · intro p hp hne hd
    exact hne.1 (uniq 7 (by norm_num) (by decide) (by simp; omega) p hp 13
      (base 13 (by norm_num) h13 (by decide) (Ne.symm hne.2)) hd (by decide))
  · exact seed 5 (by norm_num) (by decide) (by simp; omega) (five_dvd_two_pow_add_one ha')
  · exact fun q p hq hzz hp => sq q hq hzz.1 (by simpa using hzz.2) p hp
  · intro q hq hzz hd
    exact S_sq hP (prime_dvd_prime_pow hz) E hq hzz.1 (by simpa using hzz.2)
      (((hd.trans hdiv).mul_left _).mul_right _)


private theorem sieve_prime (p a : ℕ) (fac : List ℕ) (hh : p-1 = fac.prod)
    (hp : ∀ q ∈ fac, q.Prime)
    (h0 : (a : ZMod p)^(p-1) = 1)
    (h1 : ∀ q ∈ fac, (a : ZMod p)^((p-1)/q) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) h0
  intro q hq hd
  rw [hh] at hd
  obtain ⟨v, hv, hdv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hp v hv)).mp hdv
  exact h1 q hv


private theorem sieve_pow {p a : ℕ} (bits : List Bool) (x y : ℕ)
    (h : (a : ZMod p)^x = (y : ℕ)) :
    (a : ZMod p) ^ (bits.foldl (fun e b => 2*e + (if b then 1 else 0)) x) =
      (bits.foldl (fun r b => (r*r*(if b then a else 1)) % p) y : ℕ) := by
  induction bits generalizing x y with
  | nil => exact h
  | cons b bs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [pow_add, mul_comm 2, pow_mul, h, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul]
    cases b <;> simp [pow_two]

/-- Pratt's test, with all power computations reduced after each binary digit. -/
private theorem sieve_pratt (p a : ℕ) (fac : List ℕ) (hp1 : 1 < p)
    (hh : p-1 = fac.prod) (primes : ∀ q ∈ fac, q.Prime)
    (check :
      let bits := fun e : ℕ => (List.range (e.log2 + 1)).reverse.map e.testBit
      let idx := fun e => (bits e).foldl (fun v b => 2*v + if b then 1 else 0) 0
      let res := fun e => (bits e).foldl (fun r b => (r*r*(if b then a else 1)) % p) 1
      idx (p-1) = p-1 ∧ res (p-1) = 1 ∧
        ∀ q ∈ fac, idx ((p-1)/q) = (p-1)/q ∧ res ((p-1)/q) < p ∧ res ((p-1)/q) ≠ 1) :
    p.Prime := by
  let bits := fun e : ℕ => (List.range (e.log2 + 1)).reverse.map e.testBit
  let idx := fun e => (bits e).foldl (fun v b => 2*v + if b then 1 else 0) 0
  let res := fun e => (bits e).foldl (fun r b => (r*r*(if b then a else 1)) % p) 1
  have powres (e : ℕ) : (a : ZMod p)^(idx e) = (res e : ℕ) :=
    sieve_pow (bits e) 0 1 (by simp)
  rcases check with ⟨hi, hr, hw⟩
  change idx (p-1) = p-1 at hi
  change res (p-1) = 1 at hr
  apply sieve_prime p a fac hh primes
  · simpa only [hi, hr, Nat.cast_one] using powres (p-1)
  · intro q hq
    obtain ⟨hi',hlt,hne⟩ := hw q hq
    change idx ((p-1)/q) = (p-1)/q at hi'
    change res ((p-1)/q) < p at hlt
    change res ((p-1)/q) ≠ 1 at hne
    have hh' := powres ((p-1)/q)
    rw [hi'] at hh'
    rw [hh']
    intro heq
    have he := congrArg ZMod.val (show (res ((p-1)/q) : ZMod p) = ((1 : ℕ) : ZMod p) by simpa using heq)
    apply hne
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp1] using he


private theorem sieve_p3 : Nat.Prime 3 := by norm_num

private theorem sieve_p17 : Nat.Prime 17 := by norm_num

private theorem sieve_p7 : Nat.Prime 7 := by norm_num

private theorem sieve_p2 : Nat.Prime 2 := by norm_num

private theorem sieve_p197 : Nat.Prime 197 := by norm_num

set_option maxRecDepth 10000 in
private theorem sieve_p18913 : Nat.Prime 18913 := by
  apply sieve_pratt 18913 7 [2, 2, 2, 2, 2, 3, 197] (by decide) (by decide)
  · simp [sieve_p2, sieve_p3, sieve_p197]
  · decide +kernel

private theorem sieve_p11 : Nat.Prime 11 := by norm_num

private theorem sieve_p97 : Nat.Prime 97 := by norm_num

set_option maxRecDepth 10000 in
private theorem sieve_p563377 : Nat.Prime 563377 := by
  apply sieve_pratt 563377 15 [2, 2, 2, 2, 3, 11, 11, 97] (by decide) (by decide)
  · simp [sieve_p2, sieve_p3, sieve_p11, sieve_p97]
  · decide +kernel

private theorem sieve_p101 : Nat.Prime 101 := by norm_num

private theorem sieve_p5 : Nat.Prime 5 := by norm_num

private theorem sieve_p13 : Nat.Prime 13 := by norm_num

private theorem sieve_p281 : Nat.Prime 281 := by norm_num

private theorem sieve_p37 : Nat.Prime 37 := by norm_num

set_option maxRecDepth 10000 in
private theorem sieve_p29009 : Nat.Prime 29009 := by
  apply sieve_pratt 29009 3 [2, 2, 2, 2, 7, 7, 37] (by decide) (by decide)
  · simp [sieve_p2, sieve_p7, sieve_p37]
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem sieve_p232073 : Nat.Prime 232073 := by
  apply sieve_pratt 232073 3 [2, 2, 2, 29009] (by decide) (by decide)
  · simp [sieve_p2, sieve_p29009]
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem sieve_p31129845205681 : Nat.Prime 31129845205681 := by
  apply sieve_pratt 31129845205681 19 [2, 2, 2, 2, 3, 3, 3, 5, 13, 17, 281, 232073] (by decide) (by decide)
  · simp [sieve_p2, sieve_p3, sieve_p5, sieve_p13, sieve_p17, sieve_p281, sieve_p232073]
  · decide +kernel

private theorem sieve_p157 : Nat.Prime 157 := by norm_num

private theorem sieve_p79 : Nat.Prime 79 := by norm_num

private theorem sieve_8_g0 {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (hz11 : 11 ≤ z) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (ha : padicValNat 2 n % 4 = 2) (h5n : 5 ∣ n) (h7n : 7 ∣ n) (h13n : 13 ∣ n)
    (hzs : z ∈ ([11, 17, 19, 23, 41, 53] : List ℕ)) : n.factorization z % (2 * 8) ≠ 8 := by
  apply sieve_chain hn hz hz11 hs ha h5n h7n h13n
  intro P start step three seven two sq sqroot
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hzs
  rcases hzs with rfl | rfl | rfl | rfl | rfl | rfl
  · have h17 := start 17 sieve_p17 (by decide) (by decide)
    exact three 17 h17 (by decide) (by decide)
  · have h18913 := start 18913 sieve_p18913 (by decide) (by decide)
    exact seven 18913 h18913 (by decide) (by decide)
  · have h563377 := start 563377 sieve_p563377 (by decide) (by decide)
    have h101 := step 101 563377 sieve_p101 (by decide) h563377 (by decide)
    exact three 101 h101 (by decide) (by decide)
  · have h17 := start 17 sieve_p17 (by decide) (by decide)
    exact three 17 h17 (by decide) (by decide)
  · have h17 := start 17 sieve_p17 (by decide) (by decide)
    exact three 17 h17 (by decide) (by decide)
  · have h31129845205681 := start 31129845205681 sieve_p31129845205681 (by decide) (by decide)
    have h157 := step 157 31129845205681 sieve_p157 (by decide) h31129845205681 (by decide)
    have h79 := step 79 157 sieve_p79 (by decide) h157 (by decide)
    exact two 79 h79 (by decide)

private theorem sieve_p401 : Nat.Prime 401 := by norm_num

set_option maxRecDepth 10000 in
private theorem sieve_p51329 : Nat.Prime 51329 := by
  apply sieve_pratt 51329 3 [2, 2, 2, 2, 2, 2, 2, 401] (by decide) (by decide)
  · simp [sieve_p2, sieve_p401]
  · decide +kernel

private theorem sieve_p257 : Nat.Prime 257 := by norm_num

private theorem sieve_p193 : Nat.Prime 193 := by norm_num

private theorem sieve_p29 : Nat.Prime 29 := by norm_num

private theorem sieve_p137 : Nat.Prime 137 := by norm_num

private theorem sieve_p1289 : Nat.Prime 1289 := by norm_num

set_option maxRecDepth 10000 in
private theorem sieve_p10313 : Nat.Prime 10313 := by
  apply sieve_pratt 10313 3 [2, 2, 2, 1289] (by decide) (by decide)
  · simp [sieve_p2, sieve_p1289]
  · decide +kernel

private theorem sieve_p239 : Nat.Prime 239 := by norm_num

private theorem sieve_p353 : Nat.Prime 353 := by norm_num

private theorem sieve_p8699 : Nat.Prime 8699 := by norm_num

set_option maxRecDepth 10000 in
private theorem sieve_p30707471 : Nat.Prime 30707471 := by
  apply sieve_pratt 30707471 7 [2, 5, 353, 8699] (by decide) (by decide)
  · simp [sieve_p2, sieve_p5, sieve_p353, sieve_p8699]
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem sieve_p61414943 : Nat.Prime 61414943 := by
  apply sieve_pratt 61414943 5 [2, 30707471] (by decide) (by decide)
  · simp [sieve_p2, sieve_p30707471]
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem sieve_p234850742033 : Nat.Prime 234850742033 := by
  apply sieve_pratt 234850742033 3 [2, 2, 2, 2, 239, 61414943] (by decide) (by decide)
  · simp [sieve_p2, sieve_p239, sieve_p61414943]
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem sieve_p31879515457326527173216321 : Nat.Prime 31879515457326527173216321 := by
  apply sieve_pratt 31879515457326527173216321 26 [2, 2, 2, 2, 2, 2, 3, 5, 7, 17, 29, 29, 137, 10313, 234850742033] (by decide) (by decide)
  · simp [sieve_p2, sieve_p3, sieve_p5, sieve_p7, sieve_p17, sieve_p29, sieve_p137, sieve_p10313, sieve_p234850742033]
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem sieve_p15939757728663263586608161 : Nat.Prime 15939757728663263586608161 := by
  apply sieve_pratt 15939757728663263586608161 26 [2, 2, 2, 2, 2, 3, 5, 7, 17, 29, 29, 137, 10313, 234850742033] (by decide) (by decide)
  · simp [sieve_p2, sieve_p3, sieve_p5, sieve_p7, sieve_p17, sieve_p29, sieve_p137, sieve_p10313, sieve_p234850742033]
  · decide +kernel

private theorem sieve_p23 : Nat.Prime 23 := by norm_num

private theorem sieve_p43 : Nat.Prime 43 := by norm_num

private theorem sieve_p1667 : Nat.Prime 1667 := by norm_num

set_option maxRecDepth 10000 in
private theorem sieve_p13337 : Nat.Prime 13337 := by
  apply sieve_pratt 13337 3 [2, 2, 2, 1667] (by decide) (by decide)
  · simp [sieve_p2, sieve_p1667]
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem sieve_p16001 : Nat.Prime 16001 := by
  apply sieve_pratt 16001 3 [2, 2, 2, 2, 2, 2, 2, 5, 5, 5] (by decide) (by decide)
  · simp [sieve_p2, sieve_p5]
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem sieve_p32003 : Nat.Prime 32003 := by
  apply sieve_pratt 32003 2 [2, 16001] (by decide) (by decide)
  · simp [sieve_p2, sieve_p16001]
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem sieve_p17729415768919 : Nat.Prime 17729415768919 := by
  apply sieve_pratt 17729415768919 7 [2, 3, 7, 23, 43, 13337, 32003] (by decide) (by decide)
  · simp [sieve_p2, sieve_p3, sieve_p7, sieve_p23, sieve_p43, sieve_p13337, sieve_p32003]
  · decide +kernel

private theorem sieve_p487 : Nat.Prime 487 := by norm_num

private theorem sieve_p1753 : Nat.Prime 1753 := by norm_num

set_option maxRecDepth 10000 in
private theorem sieve_p136593761 : Nat.Prime 136593761 := by
  apply sieve_pratt 136593761 6 [2, 2, 2, 2, 2, 5, 487, 1753] (by decide) (by decide)
  · simp [sieve_p2, sieve_p5, sieve_p487, sieve_p1753]
  · decide +kernel

private theorem sieve_16_g0 {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (hz11 : 11 ≤ z) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (ha : padicValNat 2 n % 4 = 2) (h5n : 5 ∣ n) (h7n : 7 ∣ n) (h13n : 13 ∣ n)
    (hzs : z ∈ ([11, 17, 19, 23, 41, 53] : List ℕ)) : n.factorization z % (2 * 16) ≠ 16 := by
  apply sieve_chain hn hz hz11 hs ha h5n h7n h13n
  intro P start step three seven two sq sqroot
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hzs
  rcases hzs with rfl | rfl | rfl | rfl | rfl | rfl
  · have h51329 := start 51329 sieve_p51329 (by decide) (by decide)
    exact two 51329 h51329 (by decide)
  · have h257 := start 257 sieve_p257 (by decide) (by decide)
    exact three 257 h257 (by decide) (by decide)
  · have h97 := start 97 sieve_p97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · have h193 := start 193 sieve_p193 (by decide) (by decide)
    have h97 := step 97 193 sieve_p97 (by decide) h193 (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · have h31879515457326527173216321 := start 31879515457326527173216321 sieve_p31879515457326527173216321 (by decide) (by decide)
    have h15939757728663263586608161 := step 15939757728663263586608161 31879515457326527173216321 sieve_p15939757728663263586608161 (by decide) h31879515457326527173216321 (by decide)
    have h17729415768919 := step 17729415768919 15939757728663263586608161 sieve_p17729415768919 (by decide) h15939757728663263586608161 (by decide)
    exact two 17729415768919 h17729415768919 (by decide)
  · have h136593761 := start 136593761 sieve_p136593761 (by decide) (by decide)
    exact three 136593761 h136593761 (by decide) (by decide)


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem dyadic_core_order {q z e t : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hdiv : q ∣ 1 + z ^ e) (ht : 2 ^ t ∣ e) : 2 ^ (t + 1) ∣ q - 1 := by
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨m, rfl⟩ := ht
  let x := (z : ZMod q) ^ m
  have hneg : x ^ 2 ^ t = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdiv
    push_cast at h0
    rw [mul_comm (2 ^ t) m, pow_mul] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hhalf : x ^ 2 ^ t ≠ 1 := by
    rw [hneg]
    intro heq
    apply htwo
    linear_combination (-1 : ZMod q) * heq
  have hfull : x ^ 2 ^ (t + 1) = 1 := by
    rw [pow_succ, pow_mul, hneg]
    norm_num
  have hx : x ≠ 0 := by
    intro hx
    rw [hx, zero_pow (by positivity : 2 ^ (t + 1) ≠ 0)] at hfull
    exact zero_ne_one hfull
  have hord : orderOf x = 2 ^ (t + 1) := orderOf_eq_prime_pow hhalf hfull
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hx

theorem unitary_core_prime_progression {n z q t : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz11 : 11 ≤ z)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h5 : 5 ∣ n) (h4 : 4 ∣ n.factorization z)
    (hq : q.Prime) (hq2 : q ≠ 2) (hdiv : q ∣ 1 + z ^ n.factorization z)
    (ht : 2 ^ t ∣ n.factorization z) : q % 3 = 1 ∧ 3 * 2 ^ (t + 1) ∣ q - 1 := by
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hepos := hz.factorization_pos_of_dvd hn.2.ne' hzn
  have hqz : q ≠ z := by
    rintro rfl
    have h1 := (Nat.dvd_add_left (dvd_pow_self q hepos.ne')).mp hdiv
    exact hq.not_dvd_one h1
  have h8 : 8 ∣ q - 1 := dyadic_core_order (t := 2) hq hq2 hdiv h4
  have hqpos := hq.two_le
  have hq3 : q ≠ 3 := by omega
  have hq5 : q ≠ 5 := by omega
  obtain ⟨hP, E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by omega) hsimple
  obtain ⟨_, _, unique, _, _, _, core, _⟩ := facts hP (prime_dvd_prime_pow hz) E
  have hqP := core q hq hq2 (by simpa using hqz) hdiv
  have h5P : 5 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_five,h5,hn.2.ne'⟩⟩,
      by simpa using (show 5 ≠ z by omega)⟩
  have hres : q % 3 = 1 := by
    have hn0 : ¬ 3 ∣ q := fun hd => hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm
    have hn2 : ¬ 3 ∣ q + 1 := fun hd =>
      hq5 (unique 3 Nat.prime_three (by decide) (by simp; omega) q hqP 5 h5P hd (by decide))
    omega
  refine ⟨hres, ?_⟩
  have hcop : Nat.Coprime 3 (2 ^ (t + 1)) := (by decide : Nat.Coprime 3 2).pow_right _
  exact hcop.mul_dvd_of_dvd_of_dvd (by omega) (dyadic_core_order hq hq2 hdiv ht)


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow S_sq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem exponent_decomp {e b : ℕ} (he : e ≠ 0) (hb : 2^b ∣ e) :
    ∃ t u : ℕ, b ≤ t ∧ Odd u ∧ e = 2^t * u := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let t := padicValNat 2 e
  have ht : b ≤ t := (padicValNat_dvd_iff_le he).mp hb
  obtain ⟨u, hu⟩ : 2^t ∣ e := pow_padicValNat_dvd
  refine ⟨t, u, ht, ?_, hu⟩
  apply Nat.not_even_iff_odd.mp
  intro h
  have hnext : 2^(t+1) ∣ e := by
    rw [hu,pow_succ]
    exact mul_dvd_mul_left _ (even_iff_two_dvd.mp h)
  have bad : t+1 ≤ t := (padicValNat_dvd_iff_le he).mp hnext
  omega

private theorem seed_shape {z e : ℕ} (hz : z.Prime) (h11 : 11 ≤ z)
    (he : Even e) (he0 : 0 < e) :
    ∃ m : ℕ, 1 < m ∧ Odd m ∧ 1 + z^e = 2*m := by
  obtain ⟨j, hj⟩ := he
  have hpow : z^e = (z^j)^2 := by rw [hj, ← two_mul, mul_comm 2, pow_mul]
  have oddz := (hz.odd_of_ne_two (by omega)).pow (n := j)
  obtain ⟨k,hk⟩ := oddz
  have hval : 1 + z^e = 2 * (2*(k*k+k)+1) := by rw [hpow,hk]; ring
  refine ⟨_, ?_, ⟨k*k+k, rfl⟩, hval⟩
  have := Nat.le_pow he0 (a := z)
  omega

private theorem prime_seed_exponent {z e t u m : ℕ} (hz : z.Prime) (h11 : 11 ≤ z)
    (hu : Odd u) (he : e = 2^t*u) (ht : 1 ≤ t) (hprime : m.Prime)
    (hm : 1+z^e = 2*m) : e = 2^t := by
  have heven : Even (2^t) := Even.pow_of_ne_zero (by decide : Even 2) (by omega)
  obtain ⟨v,hv,_,hvEq⟩ := seed_shape hz h11 heven (by positivity : 0 < 2^t)
  have hd : 1+z^(2^t) ∣ 1+z^e := by
    rw [he,pow_mul]
    rw [add_comm 1, add_comm 1]
    simpa only [one_pow] using hu.nat_add_dvd_pow_add_pow (z^(2^t)) 1
  rw [hm, hvEq] at hd
  have hdvm := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
  have hvm := (Nat.dvd_prime hprime).mp hdvm
  have heq : v = m := by omega
  have hpow : z^e = z^(2^t) := by omega
  exact (pow_right_injective₀ (by omega : 0 < z) (by omega : z ≠ 1)) hpow

private theorem simple_seed_prime {n z q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz11 : 11 ≤ z)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 1+z^(n.factorization z)) :
    n.factorization q = 1 ∧ ¬ q*q ∣ 1+z^(n.factorization z) := by
  obtain ⟨hdzn,simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz,hdzn,hn.2.ne'⟩
  have he0 := hz.factorization_pos_of_dvd hn.2.ne' hdzn
  have hqz : q ≠ z := by
    intro eq
    subst q
    have hpow := dvd_pow_self z (by omega : n.factorization z ≠ 0)
    have h1 := (Nat.dvd_add_left hpow).mp hd
    exact hz.not_dvd_one h1
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzpf (by omega) simple
  have F := facts hP (prime_dvd_prime_pow hz) E
  have mem := F.2.2.2.2.2.2.1 q hq hq2 (by simpa using hqz) hd
  refine ⟨simple q (Finset.mem_of_mem_erase (Finset.mem_filter.mp mem).1) hq2 hqz, ?_⟩
  intro hd2
  exact S_sq hP (prime_dvd_prime_pow hz) E hq hq2 (by simpa using hqz)
    ((hd2.mul_left _).mul_right _)

private theorem two_seed_primes {z e m : ℕ} (hm : 1+z^e = 2*m)
    (h1 : 1 < m) (hodd : Odd m) (hcomp : ¬m.Prime)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+z^e → ¬ q*q ∣ 1+z^e) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ 2 ∧ r ≠ 2 ∧ q < r ∧ q*r ∣ m := by
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨c,hc⟩ : q ∣ m := Nat.minFac_dvd m
  have hc1 : c ≠ 1 := by rintro rfl; simp at hc; exact hcomp (hc ▸ hq)
  let r := c.minFac
  have hr : r.Prime := Nat.minFac_prime hc1
  obtain ⟨s,hs⟩ : r ∣ c := Nat.minFac_dvd c
  have prod : q*r ∣ m := ⟨s, by rw [hc,hs,mul_assoc]⟩
  have no2 : ¬ 2 ∣ m := by obtain ⟨k,hk⟩ := hodd; omega
  have hq2 : q ≠ 2 := fun eq => no2 (eq ▸ Nat.minFac_dvd m)
  have hdr : r ∣ m := (dvd_mul_left r q).trans prod
  have hr2 : r ≠ 2 := fun eq => no2 (eq ▸ hdr)
  have hqr : q ≠ r := by
    intro eq
    rw [← eq] at prod
    have hdm : m ∣ 1+z^e := hm ▸ dvd_mul_left _ _
    exact hsq q hq hq2 ((Nat.minFac_dvd m).trans hdm) (prod.trans hdm)
  rcases lt_or_gt_of_ne hqr with h | h
  · exact ⟨q,r,hq,hr,hq2,hr2,h,prod⟩
  · exact ⟨r,q,hr,hq,hr2,hq2,h, by simpa [mul_comm] using prod⟩


-- Each table entry is an explicit proper divisor of (1 + z^(2^t)) / 2.
-- The factors were found by modular search and from the public FactorDB tables.
private theorem prime_layer_interval {z t : ℕ} (divisors : List ℕ)
    (cert : ∀ i : Fin divisors.length,
      let m := (1 + z ^ (2 ^ (5 + i.val))) / 2
      2 ≤ divisors[i] ∧ divisors[i] < m ∧ divisors[i] ∣ m)
    (ht : 5 ≤ t) (hp : ((1 + z ^ (2 ^ t)) / 2).Prime) :
    5 + divisors.length ≤ t := by
  by_contra hsmall
  let i : Fin divisors.length := ⟨t - 5, by omega⟩
  have hi : 5 + i.val = t := by dsimp [i]; omega
  obtain ⟨hlo, hlt, hd⟩ := cert i
  rw [hi] at hlt hd
  exact Nat.not_prime_of_dvd_of_lt hd hlo hlt hp

theorem prime_layer_limits {z t : ℕ} (ht : 5 ≤ t) (hp : ((1 + z ^ (2 ^ t)) / 2).Prime) :
    (z = 11 → 13 ≤ t) ∧ (z = 17 → 9 ≤ t) ∧ (z = 19 → 14 ≤ t) ∧
    (z = 23 → 11 ≤ t) ∧ (z = 41 → 14 ≤ t) ∧ (z = 53 → 14 ≤ t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · exact prime_layer_interval [193, 316955440822738177, 15361, 15190529, 1578535964835518545627495431146947018052208210150401, 1760464897, 1691123713, 72019615177179018262963851313153] (by decide +kernel) ht hp
  · exact prime_layer_interval [1409, 769, 3329, 150292432920577] (by decide +kernel) ht hp
  · exact prime_layer_interval [151681, 36097, 257, 23258113, 2191178753, 18433, 286721, 3141385388033, 9509784532697089] (by decide +kernel) ht hp
  · exact prime_layer_interval [257, 1260241990896941895937, 179130288069377, 2309192848273921, 636875609089, 71786497] (by decide +kernel) ht hp
  · exact prime_layer_interval [31468795771145892353, 120577, 257, 59393, 218416129, 133121, 12289, 3391489, 30668259329] (by decide +kernel) ht hp
  · exact prime_layer_interval [3283525959862263846587393, 72577, 257, 36353, 25601, 268662329640961, 25995071489, 6279254532097, 497221633] (by decide +kernel) ht hp


/-- If the odd part of the exceptional contribution is prime, the repeated
exponent is a pure power of two. That prime occurs simply in the original number. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) → 3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    ∀ t q : ℕ, 3 ≤ t → (z ∈ ([11,17,19,23,41,53] : List ℕ) → 5 ≤ t) → n.factorization z = 2^t → q.Prime →
    1 + z^(2^t) = 2*q → 3*2^(t+1) ∣ q-1 → n.factorization q = 1 →
    ((z = 11 → 13 ≤ t) ∧ (z = 17 → 9 ≤ t) ∧ (z = 19 → 14 ≤ t) ∧
      (z = 23 → 11 ≤ t) ∧ (z = 41 → 14 ≤ t) ∧ (z = 53 → 14 ≤ t)) →
    padicValNat 2 n ≤ A

/-- In the composite case there are two distinct simple primes in the same
progression. Their product divides the odd part of the exceptional contribution. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) → 3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    ∀ t u q r : ℕ, 3 ≤ t → (z ∈ ([11,17,19,23,41,53] : List ℕ) → 5 ≤ t) → Odd u → n.factorization z = 2^t*u →
    q.Prime → r.Prime → q < r →
    3*2^(t+1) ∣ q-1 → 3*2^(t+1) ∣ r-1 →
    q*r ∣ (1+z^(n.factorization z))/2 →
    n.factorization q = 1 → n.factorization r = 1 → padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn z hz hz11 hz2100 hs he ha h20 h28 h3 h5 h7 h13
  have hzp := (hs z).mpr rfl
  have hpos := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp hzp.2.2
  obtain ⟨t,u,ht,hu,het⟩ := exponent_decomp (by omega : n.factorization z ≠ 0) (by norm_num; omega : 2^3 ∣ n.factorization z)
  have hts : z ∈ ([11,17,19,23,41,53] : List ℕ) → 5 ≤ t := by
    intro hzl
    have h8 := sieve_8_g0 hn hz hz11 hs ha h5 h7 h13 hzl
    have h16 := sieve_16_g0 hn hz hz11 hs ha h5 h7 h13 hzl
    have h32 : 32 ∣ n.factorization z := by norm_num at h8 h16; omega
    obtain ⟨k,hk⟩ := hu
    by_contra hbad
    have hcases : t = 3 ∨ t = 4 := by omega
    rcases hcases with rfl|rfl <;> norm_num at het <;> omega
  have hd : 2^t ∣ n.factorization z := ⟨u,het⟩
  obtain ⟨m, hm1, hmo, hm⟩ := seed_shape hz hz11
    (even_iff_two_dvd.mpr (by omega)) (by omega : 0 < n.factorization z)
  have hdseed : m ∣ 1+z^(n.factorization z) := hm ▸ dvd_mul_left _ _
  have h4 : 4 ∣ n.factorization z := by omega
  have simple := fun q (hq : Nat.Prime q) (hq2 : q ≠ 2) (hdq : q ∣ 1+z^(n.factorization z)) =>
    simple_seed_prime hn hz hz11 hs hq hq2 hdq
  have progression := fun q (hq : Nat.Prime q) (hq2 : q ≠ 2) (hdq : q ∣ 1+z^(n.factorization z)) =>
    (unitary_core_prime_progression hn hz hz11 hs h5 h4 hq hq2 hdq hd).2
  by_cases hp : m.Prime
  · have hm2 : m ≠ 2 := by obtain ⟨k,hk⟩ := hmo; omega
    have hex := prime_seed_exponent hz hz11 hu het (by omega) hp hm
    have hpure : ((1+z^(2^t))/2).Prime := by
      rwa [← hex, hm, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have limits : (z = 11 → 13 ≤ t) ∧ (z = 17 → 9 ≤ t) ∧ (z = 19 → 14 ≤ t) ∧
        (z = 23 → 11 ≤ t) ∧ (z = 41 → 14 ≤ t) ∧ (z = 53 → 14 ≤ t) := by
      by_cases hzl : z ∈ ([11,17,19,23,41,53] : List ℕ)
      · exact prime_layer_limits (hts hzl) hpure
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hzl
        exact ⟨fun h => (hzl.1 h).elim, fun h => (hzl.2.1 h).elim,
          fun h => (hzl.2.2.1 h).elim, fun h => (hzl.2.2.2.1 h).elim,
          fun h => (hzl.2.2.2.2.1 h).elim, fun h => (hzl.2.2.2.2.2 h).elim⟩
    apply (hA n hn z hz hz11 hz2100 hs ha h20 h28 h3 h5 h7 h13 t m ht hts hex hp
      (by rwa [← hex]) (progression m hp hm2 hdseed) (simple m hp hm2 hdseed).1 limits).trans (le_max_left A B)
  · obtain ⟨q,r,hq,hr,hq2,hr2,hlt,hprod⟩ := two_seed_primes hm hm1 hmo hp
        (fun p h₁ h₂ h₃ => (simple p h₁ h₂ h₃).2)
    have dq := ((dvd_mul_right q r).trans hprod).trans hdseed
    have dr := ((dvd_mul_left r q).trans hprod).trans hdseed
    apply (hB n hn z hz hz11 hz2100 hs ha h20 h28 h3 h5 h7 h13 t u q r ht hts hu het
      hq hr hlt (progression q hq hq2 dq) (progression r hr hr2 dr) ?_
      (simple q hq hq2 dq).1 (simple r hr hr2 dr).1).trans (le_max_right A B)
    rwa [hm, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R2
