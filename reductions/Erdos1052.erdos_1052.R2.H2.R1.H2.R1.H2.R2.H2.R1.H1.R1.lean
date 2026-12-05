import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R2.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R2.H2.R1.H1
-- Credit: @ALavault

/-!
Exact 2-adic and 3-adic forest ledgers, global successor/seed-exclusion laws, and composite
exponent exclusions narrowing small odd exponents `e < 23` to `{3, 5, 7, 11, 13, 19}` and
splitting by parity of `a`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1

open Finset

private lemma factorization_prod_eq_sum {S : Finset ℕ} {f : ℕ → ℕ} (q : ℕ)
    (hf : ∀ x ∈ S, f x ≠ 0) :
    (∏ x ∈ S, f x).factorization q = ∑ x ∈ S, (f x).factorization q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (mem_insert_self a s)
    have hs0 : (∏ x ∈ s, f x) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun x hx => hf x (mem_insert_of_mem hx))
    rw [prod_insert ha, sum_insert ha, Nat.factorization_mul ha0 hs0, Finsupp.add_apply,
      ih (fun x hx => hf x (mem_insert_of_mem hx))]

private lemma odd_pow_add_one_dvd (x d : ℕ) :
    ∀ k : ℕ, 1 + x ^ d ∣ 1 + x ^ (d * (2 * k + 1))
  | 0 => by simp
  | k + 1 => by
    have ih := odd_pow_add_one_dvd x d k
    have hmul : 1 + x ^ d ∣ x ^ d * (1 + x ^ (d * (2 * k + 1))) := ih.mul_left (x ^ d)
    have hid : (1 + x ^ (d * (2 * (k + 1) + 1))) + x ^ d * (1 + x ^ (d * (2 * k + 1))) =
        (1 + x ^ d) * (1 + x ^ (d * (2 * k + 2))) := by
      have e1 : d * (2 * (k + 1) + 1) = d * (2 * k + 2) + d := by ring
      have e2 : d * (2 * k + 2) = d * (2 * k + 1) + d := by ring
      rw [e1, pow_add, e2, pow_add]
      ring
    have htot : 1 + x ^ d ∣ (1 + x ^ (d * (2 * (k + 1) + 1))) + x ^ d * (1 + x ^ (d * (2 * k + 1))) :=
      ⟨1 + x ^ (d * (2 * k + 2)), hid⟩
    exact (Nat.dvd_add_left hmul).mp htot

private lemma one_add_three_pow_dvd {d e : ℕ} (heodd : Odd e) (hde : d ∣ e) :
    1 + 3 ^ d ∣ 1 + 3 ^ e := by
  obtain ⟨m, rfl⟩ := hde
  have hmodd : Odd m := (Nat.odd_mul.mp heodd).2
  obtain ⟨k, rfl⟩ := hmodd
  exact odd_pow_add_one_dvd 3 d k

private lemma three_pow_odd_mod_eight {e : ℕ} (heodd : Odd e) : 3 ^ e % 8 = 3 := by
  obtain ⟨k, rfl⟩ := heodd
  induction k with
  | zero => decide
  | succ k ih =>
    have heq : 3 ^ (2 * (k + 1) + 1) = 9 * 3 ^ (2 * k + 1) := by
      have ex : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [ex, pow_add]
      ring
    rw [heq, Nat.mul_mod, ih]

private lemma v2_one_add_three_pow {e : ℕ} (heodd : Odd e) :
    (1 + 3 ^ e).factorization 2 = 2 := by
  have hm8 := three_pow_odd_mod_eight heodd
  have hd4 : 2 ^ 2 ∣ 1 + 3 ^ e := by omega
  have hnd8 : ¬ 2 ^ 3 ∣ 1 + 3 ^ e := by omega
  have hge : 2 ≤ (1 + 3 ^ e).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp hd4
  have hlt : ¬ 3 ≤ (1 + 3 ^ e).factorization 2 := fun h3 =>
    hnd8 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mpr h3)
  omega

private lemma v2_and_v3_ledgers {a e : ℕ} {S : Finset ℕ}
    (ha5 : 5 ≤ a) (he3 : 3 ≤ e) (heodd : Odd e)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hbal : (1 + 2 ^ a) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * 3 ^ e * (∏ p ∈ S, p)) :
    ∑ p ∈ S, (1 + p).factorization 2 = a - 1 ∧
      (1 + 2 ^ a).factorization 3 + ∑ p ∈ S, (1 + p).factorization 3 = e := by
  have h12a0 : 1 + 2 ^ a ≠ 0 := by positivity
  have h13e0 : 1 + 3 ^ e ≠ 0 := by positivity
  have hSp1_0 : (∏ p ∈ S, (1 + p)) ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have h2pow0 : (2 : ℕ) ^ (a + 1) ≠ 0 := pow_ne_zero _ (by decide)
  have h3pow0 : (3 : ℕ) ^ e ≠ 0 := pow_ne_zero _ (by decide)
  have hSp_0 : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have h12a_f2 : (1 + 2 ^ a).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have h2 : 2 ∣ 2 ^ a := by
      rw [show a = (a - 1) + 1 by omega, pow_succ']
      exact dvd_mul_right 2 _
    have h1 : 2 ∣ 1 := (Nat.dvd_add_left h2).mp hd
    omega
  have h13e_f3 : (1 + 3 ^ e).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have h3 : 3 ∣ 3 ^ e := by
      rw [show e = (e - 1) + 1 by omega, pow_succ']
      exact dvd_mul_right 3 _
    have h1 : 3 ∣ 1 := (Nat.dvd_add_left h3).mp hd
    omega
  have h3pow_f2 : (3 ^ e).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd => by
      have := Nat.prime_two.dvd_of_dvd_pow hd; omega
  have h2pow_f3 : (2 ^ (a + 1)).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd => by
      have := Nat.prime_three.dvd_of_dvd_pow hd; omega
  have hSp_f2 : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [factorization_prod_eq_sum 2 (fun p hp => (hS p hp).1.ne_zero)]
    refine sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd fun hd => ?_
    exact (hS p hp).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).mp hd).symm
  have hSp_f3 : (∏ p ∈ S, p).factorization 3 = 0 := by
    rw [factorization_prod_eq_sum 3 (fun p hp => (hS p hp).1.ne_zero)]
    refine sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd fun hd => ?_
    exact (hS p hp).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS p hp).1).mp hd).symm
  have hf2 := congrArg (fun x => x.factorization 2) hbal
  rw [Nat.factorization_mul (mul_ne_zero h12a0 h13e0) hSp1_0, Finsupp.add_apply,
    Nat.factorization_mul h12a0 h13e0, Finsupp.add_apply, h12a_f2, v2_one_add_three_pow heodd,
    factorization_prod_eq_sum 2 (fun _ _ => by positivity),
    Nat.factorization_mul (mul_ne_zero h2pow0 h3pow0) hSp_0, Finsupp.add_apply,
    Nat.factorization_mul h2pow0 h3pow0, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    h3pow_f2, hSp_f2] at hf2
  have hf3 := congrArg (fun x => x.factorization 3) hbal
  rw [Nat.factorization_mul (mul_ne_zero h12a0 h13e0) hSp1_0, Finsupp.add_apply,
    Nat.factorization_mul h12a0 h13e0, Finsupp.add_apply, h13e_f3,
    factorization_prod_eq_sum 3 (fun _ _ => by positivity),
    Nat.factorization_mul (mul_ne_zero h2pow0 h3pow0) hSp_0, Finsupp.add_apply,
    Nat.factorization_mul h2pow0 h3pow0, Finsupp.add_apply,
    h2pow_f3, Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
    hSp_f3] at hf3
  exact ⟨by omega, by omega⟩

private lemma two_pow_even_not_dvd_three {a : ℕ} (ha : Even a) :
    (1 + 2 ^ a).factorization 3 = 0 := by
  obtain ⟨k, rfl⟩ := ha
  have hm : 2 ^ (k + k) % 3 = 1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      have heq : 2 ^ (k + 1 + (k + 1)) = 4 * 2 ^ (k + k) := by
        have ex : k + 1 + (k + 1) = (k + k) + 2 := by omega
        rw [ex, pow_add]
        ring
      rw [heq, Nat.mul_mod, ih]
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have h0 := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, hm] at h0
  norm_num at h0

private lemma two_pow_odd_dvd_three {a : ℕ} (ha : Odd a) :
    3 ∣ 1 + 2 ^ a := by
  obtain ⟨k, rfl⟩ := ha
  have hm : 2 ^ (2 * k + 1) % 3 = 2 := by
    induction k with
    | zero => decide
    | succ k ih =>
      have heq : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
        have ex : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        rw [ex, pow_add]
        ring
      rw [heq, Nat.mul_mod, ih]
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hm])

private lemma not_prime_sq_rhs {a e c : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3) :
    ¬ c ^ 2 ∣ 2 ^ (a + 1) * 3 ^ e * (∏ p ∈ S, p) := by
  classical
  intro hd
  by_cases hcS : c ∈ S
  · have hpr : ∏ p ∈ S, p = c * ∏ p ∈ S.erase c, p := (mul_prod_erase S id hcS).symm
    rw [hpr] at hd
    have hre : c * c ∣ c * (2 ^ (a + 1) * 3 ^ e * ∏ p ∈ S.erase c, p) := by
      rw [← sq]
      simpa [mul_assoc, mul_left_comm, mul_comm] using hd
    have hd1 : c ∣ 2 ^ (a + 1) * 3 ^ e * ∏ p ∈ S.erase c, p :=
      (mul_dvd_mul_iff_left hc.ne_zero).mp hre
    rcases hc.dvd_mul.mp hd1 with hleft | hprod
    · rcases hc.dvd_mul.mp hleft with h2p | h3p
      · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2p))
      · exact hc3 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h3p))
    · obtain ⟨x, hx, hcx⟩ := (hc.prime.dvd_finsetProd_iff _).mp hprod
      obtain ⟨hxne, hxS⟩ := mem_erase.mp hx
      exact hxne ((Nat.prime_dvd_prime_iff_eq hc (hS x hxS).1).mp hcx).symm
  · have hd1 : c ∣ 2 ^ (a + 1) * 3 ^ e * (∏ p ∈ S, p) := (dvd_pow_self c (by decide)).trans hd
    rcases hc.dvd_mul.mp hd1 with hleft | hprod
    · rcases hc.dvd_mul.mp hleft with h2p | h3p
      · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2p))
      · exact hc3 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h3p))
    · obtain ⟨x, hxS, hcx⟩ := (hc.prime.dvd_finsetProd_iff _).mp hprod
      exact hcS (((Nat.prime_dvd_prime_iff_eq hc (hS x hxS).1).mp hcx) ▸ hxS)

private lemma forest_laws {a e : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hbal : (1 + 2 ^ a) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * 3 ^ e * (∏ p ∈ S, p)) :
    (∀ p ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 1 + p → c ∈ S) ∧
    (∀ p ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c ^ 2 ∣ 1 + p) ∧
    (∀ p ∈ S, ∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 1 + p → c ∣ 1 + q → p = q) ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → (r ∣ 1 + 2 ^ a ∨ r ∣ 1 + 3 ^ e) → ∀ p ∈ S, ¬ r ∣ 1 + p) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hpS c hc hc2 hc3 hcp
    have hd : c ∣ (1 + 2 ^ a) * (1 + 3 ^ e) * (∏ x ∈ S, (1 + x)) :=
      (hcp.trans (dvd_prod_of_mem (fun x => 1 + x) hpS)).mul_left _
    rw [hbal] at hd
    rcases hc.dvd_mul.mp hd with hleft | hprod
    · rcases hc.dvd_mul.mp hleft with h2p | h3p
      · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2p))).elim
      · exact (hc3 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h3p))).elim
    · obtain ⟨x, hxS, hcx⟩ := (hc.prime.dvd_finsetProd_iff _).mp hprod
      exact ((Nat.prime_dvd_prime_iff_eq hc (hS x hxS).1).mp hcx) ▸ hxS
  · intro p hpS c hc hc2 hc3 hc2p
    have hd : c ^ 2 ∣ (1 + 2 ^ a) * (1 + 3 ^ e) * (∏ x ∈ S, (1 + x)) :=
      (hc2p.trans (dvd_prod_of_mem (fun x => 1 + x) hpS)).mul_left _
    rw [hbal] at hd
    exact not_prime_sq_rhs hS hc hc2 hc3 hd
  · intro p hpS q hqS c hc hc2 hc3 hcp hcq
    by_contra hne
    have hsub : ({p, q} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hpS
      · exact hqS
    have hpair : (1 + p) * (1 + q) ∣ ∏ x ∈ S, (1 + x) := by
      have hd := prod_dvd_prod_of_subset _ _ (fun x => 1 + x) hsub
      rwa [prod_pair hne] at hd
    have hd : c ^ 2 ∣ (1 + 2 ^ a) * (1 + 3 ^ e) * (∏ x ∈ S, (1 + x)) := by
      rw [sq]
      exact ((mul_dvd_mul hcp hcq).trans hpair).mul_left _
    rw [hbal] at hd
    exact not_prime_sq_rhs hS hc hc2 hc3 hd
  · intro r hr hr2 hr3 hseed p hpS hrp
    have h1 : r ∣ (1 + 2 ^ a) * (1 + 3 ^ e) := by
      rcases hseed with h2a | h3e
      · exact dvd_mul_of_dvd_left h2a _
      · exact dvd_mul_of_dvd_right h3e _
    have h2 : r ∣ ∏ x ∈ S, (1 + x) := hrp.trans (dvd_prod_of_mem (fun x => 1 + x) hpS)
    have hd : r ^ 2 ∣ (1 + 2 ^ a) * (1 + 3 ^ e) * (∏ x ∈ S, (1 + x)) := by
      rw [sq]
      exact mul_dvd_mul h1 h2
    rw [hbal] at hd
    exact not_prime_sq_rhs hS hr hr2 hr3 hd

private lemma not_dvd_21 {e : ℕ} (heodd : Odd e)
    (hqsq : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) : ¬ 21 ∣ e := by
  intro hd
  have hsub := one_add_three_pow_dvd heodd hd
  have h49 : 7 ^ 2 ∣ 1 + 3 ^ 21 := by decide
  exact hqsq 7 (by norm_num1) (by decide) (by decide) (h49.trans hsub)

private lemma exp_exclusions {a e : ℕ} {S : Finset ℕ}
    (heodd : Odd e)
    (hqsq : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hqeS : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 3 ^ e → r ∈ S)
    (hbal : (1 + 2 ^ a) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * 3 ^ e * (∏ p ∈ S, p)) :
    ∀ d ∈ ({9, 15, 17, 21, 33, 39, 57, 95, 133, 143, 209, 247} : Finset ℕ), ¬ d ∣ e := by
  obtain ⟨hstep, -, huniq, hseed⟩ := forest_laws hS hbal
  have seed3e {r d : ℕ} (hd : d ∣ e) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
      (hrd : r ∣ 1 + 3 ^ d) : r ∈ S ∧ r ∣ 1 + 3 ^ e := by
    have hre := hrd.trans (one_add_three_pow_dvd heodd hd)
    exact ⟨hqeS r hr hr2 hr3 hre, hre⟩
  intro d hd_mem hd
  simp only [mem_insert, mem_singleton] at hd_mem
  rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h19 := seed3e hd (r := 19) (by norm_num1) (by decide) (by decide) (by decide)
    have h37 := seed3e hd (r := 37) (by norm_num1) (by decide) (by decide) (by decide)
    exact hseed 19 (by norm_num1) (by decide) (by decide) (Or.inr h19.2) 37 h37.1 (by decide)
  · have h31 := seed3e hd (r := 31) (by norm_num1) (by decide) (by decide) (by decide)
    have h61 := seed3e hd (r := 61) (by norm_num1) (by decide) (by decide) (by decide)
    exact hseed 31 (by norm_num1) (by decide) (by decide) (Or.inr h31.2) 61 h61.1 (by decide)
  · have h307 := seed3e hd (r := 307) (by norm_num1) (by decide) (by decide) (by decide)
    have h1021 := seed3e hd (r := 1021) (by norm_num1) (by decide) (by decide) (by decide)
    have heq := huniq 307 h307.1 1021 h1021.1 7 (by norm_num1) (by decide) (by decide) (by decide) (by decide)
    omega
  · exact not_dvd_21 heodd hqsq hd
  · have hd3 : 3 ∣ e := (by decide : 3 ∣ 33).trans hd
    have hd11 : 11 ∣ e := (by decide : 11 ∣ 33).trans hd
    have h7 := seed3e hd3 (r := 7) (by norm_num1) (by decide) (by decide) (by decide)
    have h661 := seed3e hd11 (r := 661) (by norm_num1) (by decide) (by decide) (by decide)
    have h331 := hstep 661 h661.1 331 (by norm_num1) (by decide) (by decide) (by decide)
    have h83 := hstep 331 h331 83 (by norm_num1) (by decide) (by decide) (by decide)
    exact hseed 7 (by norm_num1) (by decide) (by decide) (Or.inr h7.2) 83 h83 (by decide)
  · have hd3 : 3 ∣ e := (by decide : 3 ∣ 39).trans hd
    have hd13 : 13 ∣ e := (by decide : 13 ∣ 39).trans hd
    have h7 := seed3e hd3 (r := 7) (by norm_num1) (by decide) (by decide) (by decide)
    have h398581 := seed3e hd13 (r := 398581) (by norm_num1) (by decide) (by decide) (by decide)
    have h617 := hstep 398581 h398581.1 617 (by norm_num1) (by decide) (by decide) (by decide)
    have h103 := hstep 617 h617 103 (by norm_num1) (by decide) (by decide) (by decide)
    have h13 := hstep 103 h103 13 (by norm_num1) (by decide) (by decide) (by decide)
    exact hseed 7 (by norm_num1) (by decide) (by decide) (Or.inr h7.2) 13 h13 (by decide)
  · have hd3 : 3 ∣ e := (by decide : 3 ∣ 57).trans hd
    have hd19 : 19 ∣ e := (by decide : 19 ∣ 57).trans hd
    have h7 := seed3e hd3 (r := 7) (by norm_num1) (by decide) (by decide) (by decide)
    have h101917 := seed3e hd19 (r := 101917) (by norm_num1) (by decide) (by decide) (by decide)
    have h389 := hstep 101917 h101917.1 389 (by norm_num1) (by decide) (by decide) (by decide)
    have h13 := hstep 389 h389 13 (by norm_num1) (by decide) (by decide) (by decide)
    exact hseed 7 (by norm_num1) (by decide) (by decide) (Or.inr h7.2) 13 h13 (by decide)
  · have hd5 : 5 ∣ e := (by decide : 5 ∣ 95).trans hd
    have hd19 : 19 ∣ e := (by decide : 19 ∣ 95).trans hd
    have h61 := seed3e hd5 (r := 61) (by norm_num1) (by decide) (by decide) (by decide)
    have h2851 := seed3e hd19 (r := 2851) (by norm_num1) (by decide) (by decide) (by decide)
    have heq := huniq 61 h61.1 2851 h2851.1 31 (by norm_num1) (by decide) (by decide) (by decide) (by decide)
    omega
  · have hd7 : 7 ∣ e := (by decide : 7 ∣ 133).trans hd
    have hd19 : 19 ∣ e := (by decide : 19 ∣ 133).trans hd
    have h547 := seed3e hd7 (r := 547) (by norm_num1) (by decide) (by decide) (by decide)
    have h137 := hstep 547 h547.1 137 (by norm_num1) (by decide) (by decide) (by decide)
    have h2851 := seed3e hd19 (r := 2851) (by norm_num1) (by decide) (by decide) (by decide)
    have heq := huniq 137 h137 2851 h2851.1 23 (by norm_num1) (by decide) (by decide) (by decide) (by decide)
    omega
  · have hd11 : 11 ∣ e := (by decide : 11 ∣ 143).trans hd
    have hd13 : 13 ∣ e := (by decide : 13 ∣ 143).trans hd
    have h67 := seed3e hd11 (r := 67) (by norm_num1) (by decide) (by decide) (by decide)
    have h398581 := seed3e hd13 (r := 398581) (by norm_num1) (by decide) (by decide) (by decide)
    have heq := huniq 67 h67.1 398581 h398581.1 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide)
    omega
  · have hd11 : 11 ∣ e := (by decide : 11 ∣ 209).trans hd
    have hd19 : 19 ∣ e := (by decide : 19 ∣ 209).trans hd
    have h661 := seed3e hd11 (r := 661) (by norm_num1) (by decide) (by decide) (by decide)
    have h331 := hstep 661 h661.1 331 (by norm_num1) (by decide) (by decide) (by decide)
    have h83 := hstep 331 h331 83 (by norm_num1) (by decide) (by decide) (by decide)
    have h101917 := seed3e hd19 (r := 101917) (by norm_num1) (by decide) (by decide) (by decide)
    have h389 := hstep 101917 h101917.1 389 (by norm_num1) (by decide) (by decide) (by decide)
    have h13 := hstep 389 h389 13 (by norm_num1) (by decide) (by decide) (by decide)
    have heq := huniq 83 h83 13 h13 7 (by norm_num1) (by decide) (by decide) (by decide) (by decide)
    omega
  · have hd13 : 13 ∣ e := (by decide : 13 ∣ 247).trans hd
    have hd19 : 19 ∣ e := (by decide : 19 ∣ 247).trans hd
    have h398581 := seed3e hd13 (r := 398581) (by norm_num1) (by decide) (by decide) (by decide)
    have h617 := hstep 398581 h398581.1 617 (by norm_num1) (by decide) (by decide) (by decide)
    have h103 := hstep 617 h617 103 (by norm_num1) (by decide) (by decide) (by decide)
    have h101917 := seed3e hd19 (r := 101917) (by norm_num1) (by decide) (by decide) (by decide)
    have h389 := hstep 101917 h101917.1 389 (by norm_num1) (by decide) (by decide) (by decide)
    have heq := huniq 103 h103 389 h389 13 (by norm_num1) (by decide) (by decide) (by decide) (by decide)
    omega

private lemma small_odd_dichotomy {e : ℕ} (he3 : 3 ≤ e) (heodd : Odd e)
    (helt : e < 23) (hn9 : ¬ 9 ∣ e) (hn15 : ¬ 15 ∣ e) (hn17 : ¬ 17 ∣ e) (hn21 : ¬ 21 ∣ e) :
    e ∈ ({3, 5, 7, 11, 13, 19} : Finset ℕ) := by
  obtain ⟨k, rfl⟩ := heodd
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 10 := by omega
  interval_cases k <;> first | decide | omega

def H1 : Prop :=
  ∀ e : ℕ, e ∈ ({3, 5, 7, 11, 13, 19} : Finset ℕ) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → Even a →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 3 ^ e)) →
      4 ≤ S.card → S ⊆ Icc 3 ((1 + 2 ^ a) * (1 + 3 ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 3 ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * 3 ^ e * (∏ p ∈ S, p) →
      ∑ p ∈ S, (1 + p).factorization 2 = a - 1 →
      ∑ p ∈ S, (1 + p).factorization 3 = e →
      (∀ p ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 1 + p → c ∈ S) →
      (∀ p ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c ^ 2 ∣ 1 + p) →
      (∀ p ∈ S, ∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 1 + p → c ∣ 1 + q → p = q) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → (r ∣ 1 + 2 ^ a ∨ r ∣ 1 + 3 ^ e) → ∀ p ∈ S, ¬ r ∣ 1 + p) →
      (∀ p ∈ S, ¬ p ∣ 1 + 2 ^ a → ¬ p ∣ 1 + 3 ^ e →
        (∃! r, r ∈ S ∧ p ∣ 1 + r) ∧ ∀ r ∈ S, p ∣ 1 + r → 2 * p ≤ 1 + r) →
      (S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + 3 ^ e)).card ≤ K

def H2 : Prop :=
  ∀ e : ℕ, e ∈ ({3, 5, 7, 11, 13, 19} : Finset ℕ) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → Odd a → 3 ∣ 1 + 2 ^ a →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 3 ^ e)) →
      4 ≤ S.card → S ⊆ Icc 3 ((1 + 2 ^ a) * (1 + 3 ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 3 ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * 3 ^ e * (∏ p ∈ S, p) →
      ∑ p ∈ S, (1 + p).factorization 2 = a - 1 →
      (1 + 2 ^ a).factorization 3 + ∑ p ∈ S, (1 + p).factorization 3 = e →
      (∀ p ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 1 + p → c ∈ S) →
      (∀ p ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c ^ 2 ∣ 1 + p) →
      (∀ p ∈ S, ∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 1 + p → c ∣ 1 + q → p = q) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → (r ∣ 1 + 2 ^ a ∨ r ∣ 1 + 3 ^ e) → ∀ p ∈ S, ¬ r ∣ 1 + p) →
      (∀ p ∈ S, ¬ p ∣ 1 + 2 ^ a → ¬ p ∣ 1 + 3 ^ e →
        (∃! r, r ∈ S ∧ p ∣ 1 + r) ∧ ∀ r ∈ S, p ∣ 1 + r → 2 * p ≤ 1 + r) →
      (S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + 3 ^ e)).card ≤ K

def H3 : Prop :=
  ∀ e : ℕ, 23 ≤ e → Odd e →
    1 + 3 ∣ 1 + 3 ^ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a →
      (∀ d ∈ ({9, 15, 17, 21, 33, 39, 57, 95, 133, 143, 209, 247} : Finset ℕ), ¬ d ∣ e) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 3 ^ e)) →
      4 ≤ S.card → S ⊆ Icc 3 ((1 + 2 ^ a) * (1 + 3 ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 3 ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * 3 ^ e * (∏ p ∈ S, p) →
      ∑ p ∈ S, (1 + p).factorization 2 = a - 1 →
      (1 + 2 ^ a).factorization 3 + ∑ p ∈ S, (1 + p).factorization 3 = e →
      (∀ p ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 1 + p → c ∈ S) →
      (∀ p ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c ^ 2 ∣ 1 + p) →
      (∀ p ∈ S, ∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 1 + p → c ∣ 1 + q → p = q) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → (r ∣ 1 + 2 ^ a ∨ r ∣ 1 + 3 ^ e) → ∀ p ∈ S, ¬ r ∣ 1 + p) →
      (∀ p ∈ S, ¬ p ∣ 1 + 2 ^ a → ¬ p ∣ 1 + 3 ^ e →
        (∃! r, r ∈ S ∧ p ∣ 1 + r) ∧ ∀ r ∈ S, p ∣ 1 + r → 2 * p ≤ 1 + r) →
      (S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + 3 ^ e)).card ≤ K

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 h3 e he3 heodd h4 hqsq
  by_cases helt : e < 23
  · by_cases hd9 : 9 ∣ e
    · refine ⟨0, fun a S ha5 h2asq hdisj hScard hSIcc hS h2aS hqeS hbal htree => ?_⟩
      exact (exp_exclusions heodd hqsq hS hqeS hbal 9 (by decide) hd9).elim
    · by_cases hd15 : 15 ∣ e
      · refine ⟨0, fun a S ha5 h2asq hdisj hScard hSIcc hS h2aS hqeS hbal htree => ?_⟩
        exact (exp_exclusions heodd hqsq hS hqeS hbal 15 (by decide) hd15).elim
      · by_cases hd17 : 17 ∣ e
        · refine ⟨0, fun a S ha5 h2asq hdisj hScard hSIcc hS h2aS hqeS hbal htree => ?_⟩
          exact (exp_exclusions heodd hqsq hS hqeS hbal 17 (by decide) hd17).elim
        · have hn21 : ¬ 21 ∣ e := not_dvd_21 heodd hqsq
          have hmem : e ∈ ({3, 5, 7, 11, 13, 19} : Finset ℕ) :=
            small_odd_dichotomy he3 heodd helt hd9 hd15 hd17 hn21
          obtain ⟨K1, hK1⟩ := h1 e hmem
          obtain ⟨K2, hK2⟩ := h2 e hmem
          refine ⟨max K1 K2, fun a S ha5 h2asq hdisj hScard hSIcc hS h2aS hqeS hbal htree => ?_⟩
          obtain ⟨hv2, hv3⟩ := v2_and_v3_ledgers ha5 he3 heodd hS hbal
          obtain ⟨f1, f2, f3, f4⟩ := forest_laws hS hbal
          rcases Nat.even_or_odd a with ha_even | ha_odd
          · have hv3' : ∑ p ∈ S, (1 + p).factorization 3 = e := by
              have hz := two_pow_even_not_dvd_three ha_even
              omega
            exact (hK1 a S ha5 ha_even h2asq hdisj hScard hSIcc hS h2aS hqeS hbal
              hv2 hv3' f1 f2 f3 f4 htree).trans (le_max_left _ _)
          · exact (hK2 a S ha5 ha_odd (two_pow_odd_dvd_three ha_odd) h2asq hdisj hScard hSIcc
              hS h2aS hqeS hbal hv2 hv3 f1 f2 f3 f4 htree).trans (le_max_right _ _)
  · obtain ⟨K3, hK3⟩ := h3 e (by omega) heodd h4 hqsq
    refine ⟨K3, fun a S ha5 h2asq hdisj hScard hSIcc hS h2aS hqeS hbal htree => ?_⟩
    obtain ⟨hv2, hv3⟩ := v2_and_v3_ledgers ha5 he3 heodd hS hbal
    obtain ⟨f1, f2, f3, f4⟩ := forest_laws hS hbal
    have hexcl := exp_exclusions heodd hqsq hS hqeS hbal
    exact hK3 a S ha5 hexcl h2asq hdisj hScard hSIcc hS h2aS hqeS hbal hv2 hv3 f1 f2 f3 f4 htree

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1
