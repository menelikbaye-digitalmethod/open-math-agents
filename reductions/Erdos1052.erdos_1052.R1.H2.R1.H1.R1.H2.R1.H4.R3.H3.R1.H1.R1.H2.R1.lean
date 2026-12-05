import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1

/-!
# Reduction of step H2 of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R1.H1.R1` (a = 8u, u odd, 257 | n, z ∈ {11, 43, 257})

Here a = padicValNat 2 n = 8u with u odd and the simple prime p = 257 divides n.  When z ≠ 257
(so z = 11 or 43), the leaf gives ¬ 3 ∣ 1 + z^e, and 257 + 1 = 2 * 3 * 43, so 257 is the unique
simple prime whose p + 1 carries the factor 3 (unitary balance, as in the merged parents).  If an
odd prime q divides a then a = 8q * odd and 2^(8q) + 1 divides 2^a + 1, whose odd prime factors other
than z are simple primes of n.  For each of the 24 primes q listed in H1 an explicit prime
c ≥ 2100, c = 2 mod 3, c = 1 mod 16q, divides 2^(8q) + 1; it would be a second simple prime with
3 | c + 1, a contradiction.  H1: z ≠ 257 with these exclusions.  H2: z = 257.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R1.H1.R1.H2
-- Credit: @usjpin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem exclude {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (h7 : 7 ≤ z) (hzlt : z < 2100)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (hf : 257 ∣ n) (hz257 : z ≠ 257)
    {d c : ℕ} (hc : c.Prime) (hlt : 2100 ≤ c)
    (h3c : c % 3 = 2) (hseed : c ∣ 2^d+1) :
    padicValNat 2 n % (2*d) ≠ d := by
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩)
    (by omega) hsimple
  obtain ⟨_, mem, unique, clash, _, nosq, _, zclash⟩ := facts hP (prime_dvd_prime_pow hz) E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  have inside {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ n) (hpz : p ≠ z) : p ∈ P := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr
      ⟨hp, hd, hn.2.ne'⟩⟩, by simpa using hpz⟩
  have h3 : 3 ∉ ({z} : Finset ℕ) := by simp; omega
  have h5 (h : 257 ∣ n) : 257 ∈ P := inside (by norm_num) (by decide) h (Ne.symm hz257)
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
  have eq := unique 3 (by norm_num) (by decide) h3 c hcm 257 (h5 hf) (by omega) (by decide)
  omega

private theorem modlem {a q : ℕ} (hq : Odd q) (ha : a % 16 = 8) (hd : q ∣ a) :
    a % (2*(8*q)) = 8*q := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨j, rfl⟩ := hq
  have hk : k % 16 = 8 := by
    have hm := Nat.mul_mod (2*j+1) k 16
    have hx : (2*j+1) % 16 < 16 := Nat.mod_lt _ (by norm_num)
    have hy : k % 16 < 16 := Nat.mod_lt _ (by norm_num)
    have hodd : (2*j+1) % 16 % 2 = 1 := by omega
    generalize (2*j+1) % 16 = x at hm hx hodd
    generalize k % 16 = y at hm hy ⊢
    rw [ha] at hm
    interval_cases x <;> interval_cases y <;> omega
  obtain ⟨m, hm⟩ : ∃ m, k = 16*m + 8 := ⟨k/16, by omega⟩
  subst hm
  have e : (2*j+1)*(16*m+8) = 8*(2*j+1) + (2*(8*(2*j+1)))*m := by ring
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 3000000 in
private theorem seeded0 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z) (hzlt : z < 2100)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (hf : 257 ∣ n) (hz257 : z ≠ 257)
    (ha : padicValNat 2 n % 16 = 8) :
    ∀ q ∈ ({7, 29, 37, 47, 67, 89, 113, 131, 163, 191} : Finset ℕ), ¬ q ∣ padicValNat 2 n := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 56) (c := 5153) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨3, by norm_num⟩ ha hq)
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 232) (c := 39594977) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨14, by norm_num⟩ ha hq)
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 296) (c := 80513) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨18, by norm_num⟩ ha hq)
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 376) (c := 3308801) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨23, by norm_num⟩ ha hq)
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 536) (c := 4289) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨33, by norm_num⟩ ha hq)
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 712) (c := 59170049) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨44, by norm_num⟩ ha hq)
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 904) (c := 3617) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨56, by norm_num⟩ ha hq)
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 1048) (c := 1211489) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨65, by norm_num⟩ ha hq)
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 1304) (c := 41729) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨81, by norm_num⟩ ha hq)
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 1528) (c := 6113) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨95, by norm_num⟩ ha hq)

set_option maxHeartbeats 3000000 in
private theorem seeded1 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z) (hzlt : z < 2100)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (hf : 257 ∣ n) (hz257 : z ≠ 257)
    (ha : padicValNat 2 n % 16 = 8) :
    ∀ q ∈ ({211, 223, 227, 233, 239, 263, 277, 307, 317, 331} : Finset ℕ), ¬ q ∣ padicValNat 2 n := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 1688) (c := 94529) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨105, by norm_num⟩ ha hq)
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 1784) (c := 784961) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨111, by norm_num⟩ ha hq)
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 1816) (c := 50849) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨113, by norm_num⟩ ha hq)
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 1864) (c := 7457) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨116, by norm_num⟩ ha hq)
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 1912) (c := 7649) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨119, by norm_num⟩ ha hq)
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 2104) (c := 58913) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨131, by norm_num⟩ ha hq)
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 2216) (c := 17729) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨138, by norm_num⟩ ha hq)
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 2456) (c := 95096321) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨153, by norm_num⟩ ha hq)
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 2536) (c := 40577) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨158, by norm_num⟩ ha hq)
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 2648) (c := 275393) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨165, by norm_num⟩ ha hq)

set_option maxHeartbeats 3000000 in
private theorem seeded2 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z) (hzlt : z < 2100)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (hf : 257 ∣ n) (hz257 : z ≠ 257)
    (ha : padicValNat 2 n % 16 = 8) :
    ∀ q ∈ ({359, 373, 383, 389} : Finset ℕ), ¬ q ∣ padicValNat 2 n := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 2872) (c := 11489) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨179, by norm_num⟩ ha hq)
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 2984) (c := 23873) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨186, by norm_num⟩ ha hq)
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 3064) (c := 122561) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨191, by norm_num⟩ ha hq)
  · intro hq
    exact exclude hn hz h7 hzlt hs hf hz257 (d := 3112) (c := 51995297) (by norm_num) (by decide) (by decide) (by decide +kernel) (modlem ⟨194, by norm_num⟩ ha hq)


/-- Open part 1: the leaf with z ≠ 257 and the 24 seeded exclusions q ∤ a. -/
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
    t = 3 →
    (t = 3 → (z = 11 ∨ z = 43 ∨ z = 257) ∧ p = 257) →
    (∀ q ∈ ({7, 29, 37, 47, 67, 89, 113, 131, 163, 191} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    (∀ q ∈ ({211, 223, 227, 233, 239, 263, 277, 307, 317, 331} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    (∀ q ∈ ({359, 373, 383, 389} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    z ≠ 257 →
    padicValNat 2 n ≤ A

/-- Open part 2: the leaf with z = 257. -/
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
    t = 3 →
    (t = 3 → (z = 11 ∨ z = 43 ∨ z = 257) ∧ p = 257) →
    z = 257 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn z hz h7 hlt hs hzo hz7 h6 h10 h14 h65 h20 h28 h8 h16 h4096 hlevels h5 t u p k hpk ht3 hcase
  by_cases hz257 : z = 257
  · exact le_trans (hB n hn z hz h7 hlt hs hzo hz7 h6 h10 h14 h65 h20 h28 h8 h16 h4096 hlevels h5 t u p k hpk ht3 hcase hz257) (le_max_right A B)
  have ha : padicValNat 2 n % 16 = 8 := by
    obtain ⟨_, ⟨j, hj⟩, hau, -⟩ := hpk
    subst ht3
    have h4 : (2:ℕ)^3 = 8 := by norm_num
    rw [h4] at hau
    omega
  have hf : 257 ∣ n := by
    obtain ⟨-, -, -, -, hpn, -⟩ := hpk
    obtain ⟨-, hp⟩ := hcase ht3
    rw [← hp]; exact hpn
  exact le_trans (hA n hn z hz h7 hlt hs hzo hz7 h6 h10 h14 h65 h20 h28 h8 h16 h4096 hlevels h5 t u p k hpk ht3 hcase (seeded0 hn hz h7 hlt hs hf hz257 ha) (seeded1 hn hz h7 hlt hs hf hz257 ha) (seeded2 hn hz h7 hlt hs hf hz257 ha) hz257) (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H2_R1
