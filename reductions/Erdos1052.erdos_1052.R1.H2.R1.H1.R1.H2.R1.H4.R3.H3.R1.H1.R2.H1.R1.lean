import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R2

/-!
# Reduction of step H1 of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R1.H1.R2` (z = 17 the unique repeated odd prime, a = 4u, u odd)

Here a = padicValNat 2 n = 4u with u odd, and every prime factor q > 3 of n other than 11 and 17 is
1 mod 3.  The unitary balance (2^a + 1)(1 + 17^e) ∏_P (p + 1) = 2^(a+1) 17^e ∏_P p (P the simple odd
primes) puts every odd prime factor c ≠ 17 of 2^a + 1 into P.  If an odd prime q divides a, then
a = 4q * odd, so 2^(4q) + 1 divides 2^a + 1.  For each of the 30 primes q < 1000 listed in H1/H2
an explicit prime c = 2 mod 3, c ∉ {3, 11, 17}, c = 1 mod 8q, divides 2^(4q) + 1; it would be a prime
factor of n that is 2 mod 3, a contradiction.  So none of these q divides a.  H1 (3 | n) and H2
(3 ∤ n) are the leaf with these exclusions added.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R1.H1.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R1.H1.R2.H1
-- Credit: @usjpin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R2_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem excl2 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (hcl : ∀ q ∈ n.primeFactors, 3 < q → q ≠ 17 → q ≠ 11 → q % 3 = 1)
    {d c : ℕ} (hc : c.Prime) (h3c : c % 3 = 2) (h17 : c ≠ 17) (h11 : c ≠ 11) (hc3 : 3 < c)
    (hseed : c ∣ 2^d+1) :
    padicValNat 2 n % (2*d) ≠ d := by
  have h17p : (17:ℕ).Prime := by norm_num
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨h17p, hzn, hn.2.ne'⟩)
    (by norm_num) hsimple
  obtain ⟨_, mem, -⟩ := facts hP (prime_dvd_prime_pow h17p) E
  rw [← Nat.factorization_def n Nat.prime_two]
  intro he
  let m := n.factorization 2
  change m % (2*d) = d at he
  have hm : m = d * (2*(m/(2*d))+1) := by
    have H := Nat.mod_add_div m (2*d)
    rw [he] at H
    calc m = d + (2*d)*(m/(2*d)) := H.symm
         _ = _ := by ring
  have hodd : Odd (2*(m/(2*d))+1) := ⟨_, rfl⟩
  have hdiv := hodd.nat_add_dvd_pow_add_pow (2^d) 1
  simp only [one_pow, ← pow_mul] at hdiv
  have hcseed : c ∣ 2^m+1 := by
    conv_rhs => rw [hm]
    exact hseed.trans hdiv
  have hcm := mem c hc (by omega) (by simp; omega) hcseed
  have hcn : c ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hcm).1).2
  have := hcl c hcn hc3 h17 h11
  omega

private theorem modlem {a q : ℕ} (hq : Odd q) (ha : a % 8 = 4) (hd : q ∣ a) :
    a % (2*(4*q)) = 4*q := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨j, rfl⟩ := hq
  have hk : k % 8 = 4 := by
    have hm := Nat.mul_mod (2*j+1) k 8
    have hx : (2*j+1) % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have hy : k % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have hodd : (2*j+1) % 8 % 2 = 1 := by omega
    generalize (2*j+1) % 8 = x at hm hx hodd
    generalize k % 8 = y at hm hy ⊢
    rw [ha] at hm
    interval_cases x <;> interval_cases y <;> omega
  obtain ⟨m, hm⟩ : ∃ m, k = 8*m + 4 := ⟨k/8, by omega⟩
  subst hm
  have e : (2*j+1)*(8*m+4) = 4*(2*j+1) + (2*(4*(2*j+1)))*m := by ring
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 3000000 in
private theorem seeded0 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (hcl : ∀ q ∈ n.primeFactors, 3 < q → q ≠ 17 → q ≠ 11 → q % 3 = 1)
    (ha : padicValNat 2 n % 8 = 4) :
    ∀ q ∈ ({11, 17, 19, 29, 31, 41, 59, 61, 67, 71} : Finset ℕ), ¬ q ∣ padicValNat 2 n := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hq
    exact excl2 hn hs hcl (d := 44) (c := 353) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨5, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 68) (c := 354689) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨8, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 76) (c := 1217) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨9, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 116) (c := 59393) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨14, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 124) (c := 290657) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨15, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 164) (c := 13121) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨20, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 236) (c := 1889) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨29, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 244) (c := 977) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨30, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 268) (c := 75041) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨33, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 284) (c := 2273) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨35, by norm_num⟩ ha hq)

set_option maxHeartbeats 3000000 in
private theorem seeded1 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (hcl : ∀ q ∈ n.primeFactors, 3 < q → q ≠ 17 → q ≠ 11 → q % 3 = 1)
    (ha : padicValNat 2 n % 8 = 4) :
    ∀ q ∈ ({79, 97, 103, 107, 109, 113, 151, 157, 163, 181} : Finset ℕ), ¬ q ∣ padicValNat 2 n := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hq
    exact excl2 hn hs hcl (d := 316) (c := 994769) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨39, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 388) (c := 25507121) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨48, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 412) (c := 40151873) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨51, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 428) (c := 4209809) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨53, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 436) (c := 598193) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨54, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 452) (c := 9041) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨56, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 604) (c := 2417) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨75, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 628) (c := 118528721) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨78, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 652) (c := 2609) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨81, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 724) (c := 2897) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨90, by norm_num⟩ ha hq)

set_option maxHeartbeats 3000000 in
private theorem seeded2 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (hcl : ∀ q ∈ n.primeFactors, 3 < q → q ≠ 17 → q ≠ 11 → q % 3 = 1)
    (ha : padicValNat 2 n % 8 = 4) :
    ∀ q ∈ ({197, 211, 227, 233, 269, 271, 281, 293, 313, 331} : Finset ℕ), ¬ q ∣ padicValNat 2 n := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hq
    exact excl2 hn hs hcl (d := 788) (c := 72497) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨98, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 844) (c := 91185761) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨105, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 908) (c := 83537) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨113, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 932) (c := 74561) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨116, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 1076) (c := 4037153) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨134, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 1084) (c := 4337) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨135, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 1124) (c := 205107521) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨140, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 1172) (c := 9377) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨146, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 1252) (c := 5009) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨156, by norm_num⟩ ha hq)
  · intro hq
    exact excl2 hn hs hcl (d := 1324) (c := 1085681) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (modlem ⟨165, by norm_num⟩ ha hq)


/-- Open part 1: the leaf with the 30 seeded exclusions q ∤ a, and 3 ∣ n. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 7 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) → (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (¬ 5 ∣ n) →
    ∀ t u p k : ℕ,
    (2 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      p.Prime ∧ p ∣ n ∧ p % 3 = 2 ∧ p ∣ Nat.fermatNumber t ∧ p = k * 2 ^ (t + 2) + 1 ∧
      (p ≠ z → ¬ 3 ∣ 1 + z ^ n.factorization z ∧ ¬ 9 ∣ p + 1)) →
    (t = 2 ∨ t = 3) →
    (t = 2 → z = 17 ∧ p = 17 ∧ 16 ∣ n.factorization z) →
    (t = 3 → (z = 11 ∨ z = 43 ∨ z = 257) ∧ p = 257) →
    z=17 → t=2 → 11∣n →
    (∀ q∈n.primeFactors, 3<q → q≠17 → q≠11 → q%3=1) →
    (∃ r∈n.primeFactors, r=43 ∧ r%66=43 ∧ 11∣r+1 ∧
      ∀ q∈n.primeFactors, 11∣1+q^n.factorization q → q=r) →
    (∀ q ∈ ({11, 17, 19, 29, 31, 41, 59, 61, 67, 71} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    (∀ q ∈ ({79, 97, 103, 107, 109, 113, 151, 157, 163, 181} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    (∀ q ∈ ({197, 211, 227, 233, 269, 271, 281, 293, 313, 331} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    3 ∣ n →
    padicValNat 2 n ≤ A

/-- Open part 2: the leaf with the 30 seeded exclusions q ∤ a, and 3 ∤ n. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 7 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) → (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (¬ 5 ∣ n) →
    ∀ t u p k : ℕ,
    (2 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      p.Prime ∧ p ∣ n ∧ p % 3 = 2 ∧ p ∣ Nat.fermatNumber t ∧ p = k * 2 ^ (t + 2) + 1 ∧
      (p ≠ z → ¬ 3 ∣ 1 + z ^ n.factorization z ∧ ¬ 9 ∣ p + 1)) →
    (t = 2 ∨ t = 3) →
    (t = 2 → z = 17 ∧ p = 17 ∧ 16 ∣ n.factorization z) →
    (t = 3 → (z = 11 ∨ z = 43 ∨ z = 257) ∧ p = 257) →
    z=17 → t=2 → 11∣n →
    (∀ q∈n.primeFactors, 3<q → q≠17 → q≠11 → q%3=1) →
    (∃ r∈n.primeFactors, r=43 ∧ r%66=43 ∧ 11∣r+1 ∧
      ∀ q∈n.primeFactors, 11∣1+q^n.factorization q → q=r) →
    (∀ q ∈ ({11, 17, 19, 29, 31, 41, 59, 61, 67, 71} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    (∀ q ∈ ({79, 97, 103, 107, 109, 113, 151, 157, 163, 181} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    (∀ q ∈ ({197, 211, 227, 233, 269, 271, 281, 293, 313, 331} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    ¬ 3 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn z hz h7 hlt hs hzo hz7 h6 h10 h14 h65 h20 h28 h8 h16 h4096 hlevels h5 t u p k hpk ht ht2 ht3 hz17 ht2' h11 hcl hr
  have ha : padicValNat 2 n % 8 = 4 := by
    obtain ⟨_, ⟨j, hj⟩, hau, -⟩ := hpk
    subst ht2'
    have h4 : (2:ℕ)^2 = 4 := by norm_num
    rw [h4] at hau
    omega
  have hs17 : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17 := by rw [← hz17]; exact hs
  have hX := 0
  by_cases h3 : 3 ∣ n
  · exact le_trans (hA n hn z hz h7 hlt hs hzo hz7 h6 h10 h14 h65 h20 h28 h8 h16 h4096 hlevels h5 t u p k hpk ht ht2 ht3 hz17 ht2' h11 hcl hr (seeded0 hn hs17 hcl ha) (seeded1 hn hs17 hcl ha) (seeded2 hn hs17 hcl ha) h3) (le_max_left A B)
  · exact le_trans (hB n hn z hz h7 hlt hs hzo hz7 h6 h10 h14 h65 h20 h28 h8 h16 h4096 hlevels h5 t u p k hpk ht ht2 ht3 hz17 ht2' h11 hcl hr (seeded0 hn hs17 hcl ha) (seeded1 hn hs17 hcl ha) (seeded2 hn hs17 hcl ha) h3) (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R2_H1_R1
