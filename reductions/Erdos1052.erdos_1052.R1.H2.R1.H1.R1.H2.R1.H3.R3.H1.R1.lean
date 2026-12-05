import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H1
-- Credit: @builtfirst-ops
-- uses note #232220 (the 769 to 11 chain for odd a, by @ayutaz)

/-!
# Eight more dyadic layers of the five-exponent, and layer six for odd `a`

Write `a = v₂(n)`, `e` for the exponent of 5 and `P` for the simple odd primes
of the balance. The three-adic valuation of the balance is at most one, so
`P` holds at most one prime that is two modulo three, and none when `a` is odd
(then three divides `2^a+1`). A prime `q ≠ 2, 5` dividing `5^e+1` lies in `P`,
and every odd prime `r ≠ 3, 5` of `q+1` for `q ∈ P` lies in `P` as well.

* `v₂(e) = 7, 9, 11, 13, 15`: the seeds 257, 19457, 1503233, 163841, 65537
  are two modulo three.
* `v₂(e) = 8`: the seed 1655809 gives 47 and 271, and 271 gives 17.
* `v₂(e) = 16`: the seed 39714817 gives 11 and 138863.
* `v₂(e) = 17`: the seed 786433 gives 11 and 35747.
  Each of these three layers yields two distinct primes in `P` that are two
  modulo three, a contradiction for every `a`.
* `v₂(e) = 6` with `a` odd: the seed 769 gives 11.

H1 is the even-`a` case and H2 the odd-`a` case, each with these layers removed.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3

theorem cert (m k : ℕ)
    (h : ((Nat.rec (5%m) (fun _ r => (r*r)%m) k) + 1)%m = 0) :
    m ∣ 5^(2^k)+1 := by
  have eval (j : ℕ) : Nat.rec (5%m) (fun _ r => (r*r)%m) j = 5^(2^j)%m := by
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [ih, pow_succ 2 j, pow_mul, pow_two]
      exact (Nat.mul_mod _ _ _).symm
  apply Nat.dvd_of_mod_eq_zero
  simpa only [eval, Nat.mod_add_mod] using h

theorem lift {q k t : ℕ} (hq : q ∣ 5^(2^k)+1) (ht : Odd t) : q ∣ 1+5^(2^k*t) := by
  have h := ht.nat_add_dvd_pow_add_pow (5^(2^k)) 1
  rw [one_pow, ← pow_mul] at h
  rw [Nat.add_comm]
  exact hq.trans h

theorem balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hunique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (2^(padicValNat 2 n)+1)*(1+5^(n.factorization 5))*(∏ p ∈ P,(p+1)) =
        2^(padicValNat 2 n+1)*5^(n.factorization 5)*∏ p ∈ P, p := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 5 → n.factorization r = 1 := by
    intro r hr hr2 hr5
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := by
      intro h
      exact hr5 ((hunique r).mp ⟨hp,hr2,(hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h5sq := ((hunique 5).mpr rfl).2.2
  have h5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (dvd_pow_self 5 (by decide : 2 ≠ 0)).trans h5sq, hn0⟩
  obtain ⟨hP,E⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn h5 (by decide) hs
  refine ⟨_, hP, ?_⟩
  simpa only [Nat.factorization_def n Nat.prime_two] using E

section

variable {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
  (E : (2^a+1)*(1+5^e)*(∏ p ∈ P,(p+1)) = 2^(a+1)*5^e*∏ p ∈ P, p)
include hP E

theorem seed_mem {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hd : q ∣ 1+5^e) :
    q ∈ P :=
  (FiveSupport.simple_prime (fun p hp => (hP p hp).1) hq hq2 hq5
    (F := 1+5^e) (G := (2^a+1)*(∏ p ∈ P,(p+1))) (by rw [← E]; ring) hd).1

theorem succ_mem {q r : ℕ} (hq : q ∈ P) (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (hd : r ∣ q+1) : r ∈ P :=
  (FiveSupport.simple_prime (fun p hp => (hP p hp).1) hr hr2 hr5
    (F := ∏ p ∈ P,(p+1)) (G := (2^a+1)*(1+5^e)) (by rw [← E]; ring)
    (hd.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hq))).1

theorem odd_bad (ha : Odd a) {r : ℕ} (hr : r ∈ P) (hm : r % 3 = 2) : False := by
  have h3 : 3 ∣ 2^a+1 := by
    have h := ha.nat_add_dvd_pow_add_pow 2 1
    simpa using (show 3 ∣ 2+1 by norm_num).trans h
  have hr3 : 3 ∣ r+1 := by omega
  have hd := hr3.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hr)
  apply FiveSupport.no_nine (fun p hp => (hP p hp).1) E
  rw [show (9:ℕ) = 3*3 by norm_num, mul_right_comm]
  exact (mul_dvd_mul h3 hd).mul_right _

theorem layer6 (ha : Odd a) {t : ℕ} (ht : Odd t) (he : e = 2^6*t) : False := by
  subst he
  have h1 := seed_mem hP E (q := 769) (by norm_num) (by norm_num) (by norm_num)
    (lift (cert 769 6 (by decide +kernel)) ht)
  have h2 := succ_mem hP E h1 (r := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact odd_bad hP E ha h2 (by norm_num)

theorem layer8 {t : ℕ} (ht : Odd t) (he : e = 2^8*t) : False := by
  subst he
  have h1 := seed_mem hP E (q := 1655809) (by norm_num) (by norm_num) (by norm_num)
    (lift (cert 1655809 8 (by decide +kernel)) ht)
  have h47 := succ_mem hP E h1 (r := 47) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h271 := succ_mem hP E h1 (r := 271) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h17 := succ_mem hP E h271 (r := 17) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  exact FiveSupport.no_pair_bad (fun p hp => (hP p hp).1) E h47 h17 (by norm_num)
    (by norm_num) (by norm_num)

theorem layer16 {t : ℕ} (ht : Odd t) (he : e = 2^16*t) : False := by
  subst he
  have h1 := seed_mem hP E (q := 39714817) (by norm_num) (by norm_num) (by norm_num)
    (lift (cert 39714817 16 (by decide +kernel)) ht)
  have h11 := succ_mem hP E h1 (r := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := succ_mem hP E h1 (r := 138863) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  exact FiveSupport.no_pair_bad (fun p hp => (hP p hp).1) E h11 hb (by norm_num)
    (by norm_num) (by norm_num)

theorem layer17 {t : ℕ} (ht : Odd t) (he : e = 2^17*t) : False := by
  subst he
  have h1 := seed_mem hP E (q := 786433) (by norm_num) (by norm_num) (by norm_num)
    (lift (cert 786433 17 (by decide +kernel)) ht)
  have h11 := succ_mem hP E h1 (r := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := succ_mem hP E h1 (r := 35747) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  exact FiveSupport.no_pair_bad (fun p hp => (hP p hp).1) E h11 hb (by norm_num)
    (by norm_num) (by norm_num)

end

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (Odd (n.factorization 5) → n.factorization 5 % 6 = 1) →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → padicValNat 2 n % 6 ≠ 5 → padicValNat 2 n % 10 ≠ 5 →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    8 ∣ n.factorization 5 →
    (∀ k ∈ ({19, 23, 24, 32} : Finset ℕ), ∀ t : ℕ, Odd t → n.factorization 5 ≠ 2^k*t) →
    (∀ m : ℕ, Odd m → m ∣ n.factorization 5 → m.divisors.card ≤ padicValNat 2 n) →
    Even (padicValNat 2 n) →
    (∀ k ∈ ({7, 8, 9, 11, 13, 15, 16, 17} : Finset ℕ), ∀ t : ℕ, Odd t →
      n.factorization 5 ≠ 2^k*t) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (Odd (n.factorization 5) → n.factorization 5 % 6 = 1) →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → padicValNat 2 n % 6 ≠ 5 → padicValNat 2 n % 10 ≠ 5 →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    8 ∣ n.factorization 5 →
    (∀ k ∈ ({19, 23, 24, 32} : Finset ℕ), ∀ t : ℕ, Odd t → n.factorization 5 ≠ 2^k*t) →
    (∀ m : ℕ, Odd m → m ∣ n.factorization 5 → m.divisors.card ≤ padicValNat 2 n) →
    Odd (padicValNat 2 n) →
    (∀ k ∈ ({7, 8, 9, 11, 13, 15, 16, 17} : Finset ℕ), ∀ t : ℕ, Odd t →
      n.factorization 5 ≠ 2^k*t) →
    (∀ t : ℕ, Odd t → n.factorization 5 ≠ 2^6*t) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hu he hoe hsmall h6a h6b h10 h14 hdy h8 hk hcard
  obtain ⟨support, -⟩ := FiveSupport.support_of_unitaryPerfect hn hu
  obtain ⟨P, hP, E⟩ := balance hn hu
  have hlay : ∀ k ∈ ({7, 8, 9, 11, 13, 15, 16, 17} : Finset ℕ), ∀ t : ℕ, Odd t →
      n.factorization 5 ≠ 2^k*t := by
    intro k hk t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact FiveDyadic.excludeSeed support (m := 257) (by decide) (by decide)
        (cert _ 7 (by decide +kernel)) t ht
    · exact fun h => layer8 hP E ht h
    · exact FiveDyadic.excludeSeed support (m := 19457) (by decide) (by decide)
        (cert _ 9 (by decide +kernel)) t ht
    · exact FiveDyadic.excludeSeed support (m := 1503233) (by decide) (by decide)
        (cert _ 11 (by decide +kernel)) t ht
    · exact FiveDyadic.excludeSeed support (m := 163841) (by decide) (by decide)
        (cert _ 13 (by decide +kernel)) t ht
    · exact FiveDyadic.excludeSeed support (m := 65537) (by decide) (by decide)
        (cert _ 15 (by decide +kernel)) t ht
    · exact fun h => layer16 hP E ht h
    · exact fun h => layer17 hP E ht h
  rcases Nat.even_or_odd (padicValNat 2 n) with ha | ha
  · exact le_trans (hA n hn hu he hoe hsmall h6a h6b h10 h14 hdy h8 hk hcard ha hlay)
      (le_max_left A B)
  · exact le_trans (hB n hn hu he hoe hsmall h6a h6b h10 h14 hdy h8 hk hcard ha hlay
      (fun t ht h => layer6 hP E ha ht h)) (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H1_R1
