import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
-- Credit: @survexman
-- uses note #269646 (odd e forces a = 2 mod 4, by @miracleyacchi-lab) and the
-- balance extraction of the merged sibling reduction R3.H1.R1 (@builtfirst-ops)

/-!
# Parity split of the five-exponent; odd exponent forces `a ≡ 2 (mod 4)`

Write `a = v₂(n)`, `e = v₅(n)` and `P` for the simple odd primes of the balance
`(2^a+1)(1+5^e)∏(p+1) = 2^(a+1) 5^e ∏ p`.

When `e` is odd, three divides `1+5^e`, so no prime of `P` is two modulo three
(otherwise nine divides the left side). Consequences proved here:

* `a` is not odd (three would divide `2^a+1`), and `4 ∤ a` (then `2^a+1` is two
  modulo three and modulo five, so it has a prime factor two modulo three other
  than 2 and 5, which lies in `P`). Hence `a % 4 = 2`; this makes all the
  residue conditions on `a` of the parent step redundant.
* `l ∤ e` for `l = 11, 17, 23, 41, 43, 47, 53, 59, 61`: a prime `q ∣ 1+5^l` lies
  in `P`, and following odd primes of `q+1` reaches a prime two modulo three.
  Witness chains: 11: 23; 17: 3061, 1531, 383; 23: 47; 41: 83; 43: 9547, 11;
  47: 2069; 53: 107; 59: 827; 61: 9029.
* `b ∤ a` for `b = 5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47`: the same with a
  prime `q ∣ 2^(2b)+1`. Chains: 5: 41; 7: 29; 9: 109, 11; 13: 53; 17: 137;
  19: 229, 23; 23: 1013; 31: 8681; 37: 149; 41: 10169; 43: 173; 47: 3761.

H1 is the odd-`e` case with these facts, H2 the even-`e` case (hypotheses kept).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3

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

theorem sixteen_pow (k : ℕ) : 16^(k+1) % 30 = 16 := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

section

variable {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
  (E : (2^a+1)*(1+5^e)*(∏ p ∈ P,(p+1)) = 2^(a+1)*5^e*∏ p ∈ P, p)
include hP E

theorem five_mem {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hd : q ∣ 1+5^e) :
    q ∈ P :=
  (FiveSupport.simple_prime (fun p hp => (hP p hp).1) hq hq2 hq5
    (F := 1+5^e) (G := (2^a+1)*(∏ p ∈ P,(p+1))) (by rw [← E]; ring) hd).1

theorem two_mem {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hd : q ∣ 2^a+1) :
    q ∈ P :=
  (FiveSupport.simple_prime (fun p hp => (hP p hp).1) hq hq2 hq5
    (F := 2^a+1) (G := (1+5^e)*(∏ p ∈ P,(p+1))) (by rw [← E]; ring) hd).1

theorem succ_mem {q r : ℕ} (hq : q ∈ P) (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (hd : r ∣ q+1) : r ∈ P :=
  (FiveSupport.simple_prime (fun p hp => (hP p hp).1) hr hr2 hr5
    (F := ∏ p ∈ P,(p+1)) (G := (2^a+1)*(1+5^e)) (by rw [← E]; ring)
    (hd.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hq))).1

theorem bad (he : Odd e) {q : ℕ} (hq : q ∈ P) (hm : q % 3 = 2) : False :=
  FiveSupport.no_bad_simple_odd (fun p hp => (hP p hp).1) E he hq hm

theorem a_mod_four (he : Odd e) (ha : a ≠ 0) : a % 4 = 2 := by
  rcases Nat.even_or_odd a with hae | hao
  · by_contra h
    have h4 : 4 ∣ a := by
      rcases hae with ⟨k, rfl⟩
      omega
    obtain ⟨k, rfl⟩ := h4
    obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    have h30 : 2^(4*(j+1)) % 30 = 16 := by
      rw [pow_mul]
      exact sixteen_pow j
    obtain ⟨q, hq, hqd, hq3⟩ := FiveExponent.prime_mod_three (2^(4*(j+1))+1) (by omega)
    have hq2 : q ≠ 2 := by
      rintro rfl
      have := Nat.mod_eq_zero_of_dvd hqd
      omega
    have hq5 : q ≠ 5 := by
      rintro rfl
      have := Nat.mod_eq_zero_of_dvd hqd
      omega
    exact bad hP E he (two_mem hP E hq hq2 hq5 hqd) hq3
  · exfalso
    have h3 : 3 ∣ 2^a+1 := by
      have h := hao.nat_add_dvd_pow_add_pow 2 1
      simpa using (show 3 ∣ 2+1 by norm_num).trans h
    have h6 := Odd.nat_add_dvd_pow_add_pow 1 5 he
    rw [one_pow] at h6
    have h3' : 3 ∣ 1 + 5^e := (show 3 ∣ 1+5 by decide).trans h6
    apply FiveSupport.no_nine (fun p hp => (hP p hp).1) E
    rw [show (9:ℕ) = 3*3 by norm_num]
    exact (mul_dvd_mul h3 h3').mul_right _

theorem kill_e (he : Odd e) {l q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hd : q ∣ 1+5^l) (hl : l ∣ e) : q ∈ P := by
  obtain ⟨t, rfl⟩ := hl
  have ht : Odd t := (Nat.odd_mul.mp he).2
  have h := ht.nat_add_dvd_pow_add_pow (5^l) 1
  rw [one_pow, ← pow_mul] at h
  apply five_mem hP E hq hq2 hq5
  rw [Nat.add_comm]
  rw [Nat.add_comm] at hd
  exact hd.trans h

theorem kill_a (ha : a % 4 = 2) {b q : ℕ} (hbo : Odd b) (hq : q.Prime) (hq2 : q ≠ 2)
    (hq5 : q ≠ 5) (hd : q ∣ 2^(2*b)+1) (hb : b ∣ a) : q ∈ P := by
  obtain ⟨t, rfl⟩ := hb
  have hev : Even (b*t) := by
    rw [Nat.even_iff]
    omega
  have hte : Even t := by
    rcases Nat.even_mul.mp hev with h | h
    · exact absurd hbo (Nat.not_odd_iff_even.mpr h)
    · exact h
  obtain ⟨s, rfl⟩ := hte
  have hs : Odd s := by
    by_contra hs'
    rw [Nat.not_odd_iff_even] at hs'
    obtain ⟨u, rfl⟩ := hs'
    have : b*(u+u+(u+u)) = 4*(b*u) := by ring
    omega
  have h := hs.nat_add_dvd_pow_add_pow (2^(2*b)) 1
  rw [one_pow, ← pow_mul] at h
  apply two_mem hP E hq hq2 hq5
  rw [show b*(s+s) = 2*b*s by ring]
  exact hd.trans h

end

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    n.factorization 5 % 6 = 1 →
    (∀ l ∈ ({5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 11497, 18013, 11071} : Finset ℕ),
      ¬ l ∣ n.factorization 5) →
    padicValNat 2 n % 4 = 2 →
    (∀ b ∈ ({5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47} : Finset ℕ), ¬ b ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → padicValNat 2 n % 6 ≠ 5 → padicValNat 2 n % 10 ≠ 5 →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (¬ 8 ∣ n.factorization 5) →
    (∀ l ∈ ({11497, 18013, 11071} : Finset ℕ), ¬ l ∣ n.factorization 5) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hu he hoe hsmall h6a h6b h10 h14 hdy h8 hbig
  rcases Nat.even_or_odd (n.factorization 5) with hee | heo
  · exact le_trans (hB n hn hu he hee hsmall h6a h6b h10 h14 hdy h8 hbig) (le_max_right A B)
  apply le_trans _ (le_max_left A B)
  obtain ⟨P, hP, E⟩ := balance hn hu
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha0 : padicValNat 2 n ≠ 0 := by
    have := one_le_padicValNat_of_dvd hn0
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn)
    omega
  have ha4 := a_mod_four hP E heo ha0
  refine hA n hn hu he (hoe heo) ?_ ha4 ?_
  · intro l hl hdiv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := hsmall 5 (by simp)
      obtain ⟨t, ht⟩ := hdiv
      obtain ⟨u, hu⟩ := heo
      omega
    · have h := hsmall 7 (by simp)
      obtain ⟨t, ht⟩ := hdiv
      obtain ⟨u, hu⟩ := heo
      omega
    ·
      have h0 := kill_e hP E heo (q := 23) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) hdiv
      exact bad hP E heo h0 (by norm_num)
    · have h := hsmall 13 (by simp)
      obtain ⟨t, ht⟩ := hdiv
      obtain ⟨u, hu⟩ := heo
      omega
    ·
      have h0 := kill_e hP E heo (q := 3061) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) hdiv
      have h1 := succ_mem hP E h0 (r := 1531) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h2 := succ_mem hP E h1 (r := 383) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact bad hP E heo h2 (by norm_num)
    · have h := hsmall 19 (by simp)
      obtain ⟨t, ht⟩ := hdiv
      obtain ⟨u, hu⟩ := heo
      omega
    ·
      have h0 := kill_e hP E heo (q := 47) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) hdiv
      exact bad hP E heo h0 (by norm_num)
    · have h := hsmall 29 (by simp)
      obtain ⟨t, ht⟩ := hdiv
      obtain ⟨u, hu⟩ := heo
      omega
    · have h := hsmall 31 (by simp)
      obtain ⟨t, ht⟩ := hdiv
      obtain ⟨u, hu⟩ := heo
      omega
    · have h := hsmall 37 (by simp)
      obtain ⟨t, ht⟩ := hdiv
      obtain ⟨u, hu⟩ := heo
      omega
    ·
      have h0 := kill_e hP E heo (q := 83) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) hdiv
      exact bad hP E heo h0 (by norm_num)
    ·
      have h0 := kill_e hP E heo (q := 9547) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) hdiv
      have h1 := succ_mem hP E h0 (r := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact bad hP E heo h1 (by norm_num)
    ·
      have h0 := kill_e hP E heo (q := 2069) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) hdiv
      exact bad hP E heo h0 (by norm_num)
    ·
      have h0 := kill_e hP E heo (q := 107) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) hdiv
      exact bad hP E heo h0 (by norm_num)
    ·
      have h0 := kill_e hP E heo (q := 827) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) hdiv
      exact bad hP E heo h0 (by norm_num)
    ·
      have h0 := kill_e hP E heo (q := 9029) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) hdiv
      exact bad hP E heo h0 (by norm_num)
    · exact hbig 11497 (by simp) hdiv
    · exact hbig 18013 (by simp) hdiv
    · exact hbig 11071 (by simp) hdiv
  · intro b hb hdiv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have h0 := kill_a hP E ha4 (by decide) (q := 41) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) hdiv
      exact bad hP E heo h0 (by norm_num)
    ·
      have h0 := kill_a hP E ha4 (by decide) (q := 29) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) hdiv
      exact bad hP E heo h0 (by norm_num)
    ·
      have h0 := kill_a hP E ha4 (by decide) (q := 109) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) hdiv
      have h1 := succ_mem hP E h0 (r := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact bad hP E heo h1 (by norm_num)
    ·
      have h0 := kill_a hP E ha4 (by decide) (q := 53) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) hdiv
      exact bad hP E heo h0 (by norm_num)
    ·
      have h0 := kill_a hP E ha4 (by decide) (q := 137) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) hdiv
      exact bad hP E heo h0 (by norm_num)
    ·
      have h0 := kill_a hP E ha4 (by decide) (q := 229) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) hdiv
      have h1 := succ_mem hP E h0 (r := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact bad hP E heo h1 (by norm_num)
    ·
      have h0 := kill_a hP E ha4 (by decide) (q := 1013) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) hdiv
      exact bad hP E heo h0 (by norm_num)
    ·
      have h0 := kill_a hP E ha4 (by decide) (q := 8681) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) hdiv
      exact bad hP E heo h0 (by norm_num)
    ·
      have h0 := kill_a hP E ha4 (by decide) (q := 149) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) hdiv
      exact bad hP E heo h0 (by norm_num)
    ·
      have h0 := kill_a hP E ha4 (by decide) (q := 10169) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) hdiv
      exact bad hP E heo h0 (by norm_num)
    ·
      have h0 := kill_a hP E ha4 (by decide) (q := 173) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) hdiv
      exact bad hP E heo h0 (by norm_num)
    ·
      have h0 := kill_a hP E ha4 (by decide) (q := 3761) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) hdiv
      exact bad hP E heo h0 (by norm_num)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R1
