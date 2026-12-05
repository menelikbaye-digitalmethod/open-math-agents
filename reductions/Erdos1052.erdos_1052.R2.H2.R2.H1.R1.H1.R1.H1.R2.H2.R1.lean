import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H1.R2.H2
-- Credit: @benjorgensen02-glitch
-- The ternary elimination of the cores was already carried out on the neighbouring branch, in the merged reduction
-- Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H1.R1.H1.R1 by @gdyan2022, which rests on the seed prime used by
-- S. W. Graham (Fibonacci Quarterly 27, 1989). Here it is applied to the two-prime form of the question.
-- The application to this step was first proposed by Gemini and checked in Lean here.

/-!
Write t = v₂(a), F = 2^(2^t)+1 and U(c) for the product of 1 + p^e over the prime powers of the core c.
For t above c the number F supplies a prime s in S with s ≡ 2 (mod 3), so 3 divides 1 + s. Comparing the
exact powers of three in the balance equation gives
v₃(U(c)) + ∑ v₃(1 + x) = v₃(c) + (1 if 3 ∈ S, else 0).
Hence no solution exists when v₃(U(c)) ≥ max(1, v₃(c)), and only two families of cores remain:
H1: cores prime to three in which every prime 2 (mod 3) has even exponent. Then 3 ∈ S, the prime s is the only
member of S that is 2 (mod 3), and 9 does not divide s + 1.
H2: cores divisible by three with v₃(U(c)) < v₃(c), with the exact ternary budget as a premise.
Each hypothesis asks for the same bound as the step, for fewer cores and with more premises.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R2_H2_R1

/-- Cores prime to three with no odd power of a prime that is 2 modulo 3. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) → ¬ 3 ∣ c →
    (∀ q ∈ c.primeFactors, q % 3 = 2 → Even (c.factorization q)) →
    ∃ K T D : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let F := 2 ^ (2 ^ padicValNat 2 a) + 1
      5 ≤ a → 4 ≤ S.card → K < S.card → T < padicValNat 2 a → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      2 ^ a + 1 ∣ c * (∏ p ∈ S, p) →
      3 ∈ S →
      (∃ s ∈ S, s % 3 = 2 ∧ s ∣ F ∧ ¬ 9 ∣ s + 1 ∧ ∀ x ∈ S, x % 3 = 2 → x = s) →
      ∀ p ∈ S, ∀ r ∈ S, p ≠ r → p ∣ F → r ∣ 2 ^ a + 1 → min p r ≤ D

/-- Cores divisible by three whose fixed unitary sum has a smaller power of three than the core. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) → 3 ∣ c →
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization 3 < c.factorization 3 →
    ∃ K T D : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let F := 2 ^ (2 ^ padicValNat 2 a) + 1
      5 ≤ a → 4 ≤ S.card → K < S.card → T < padicValNat 2 a → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      2 ^ a + 1 ∣ c * (∏ p ∈ S, p) →
      (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization 3 +
        (∑ x ∈ S, (1 + x).factorization 3) = c.factorization 3 →
      (∃ s ∈ S, s % 3 = 2 ∧ s ∣ F) →
      ∀ p ∈ S, ∀ r ∈ S, p ≠ r → p ∣ F → r ∣ 2 ^ a + 1 → min p r ≤ D

theorem exists_prime_two_mod_three (n : ℕ) (h : n % 3 = 2) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hp := Nat.minFac_prime (n := n) (by omega)
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    by_cases hp3 : n.minFac % 3 = 2
    · exact ⟨_, hp, Nat.minFac_dvd n, hp3⟩
    · have h' : (n.minFac % 3) * (m % 3) % 3 = 2 := by
        rw [← Nat.mul_mod, ← hm]
        exact h
      have hm3 : m % 3 = 2 := by
        rcases (show n.minFac % 3 = 0 ∨ n.minFac % 3 = 1 by omega) with h0 | h0 <;>
          rw [h0] at h' <;> omega
      have hmn : m < n := by
        have h2 := hp.two_le
        have h3 : 2 * m ≤ n.minFac * m := Nat.mul_le_mul_right m h2
        omega
      obtain ⟨p, hpp, hd, h3⟩ := ih m hmn hm3
      exact ⟨p, hpp, hd.trans (Dvd.intro_left _ hm.symm), h3⟩

theorem fermat_prime_lower {t q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (h : q ∣ 2 ^ (2 ^ t) + 1) :
    2 ^ (t + 1) < q := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (2 < q) := ⟨lt_of_le_of_ne hq.two_le (Ne.symm hq2)⟩
  have hneg : (2 : ZMod q) ^ (2 ^ t) = -1 := by
    have h1 : ((2 ^ (2 ^ t) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hord : orderOf (2 : ZMod q) = 2 ^ (t + 1) := by
    apply orderOf_eq_prime_pow
    · rw [hneg]
      exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, hneg, neg_one_sq]
  have h0 : (2 : ZMod q) ≠ 0 := by
    intro h2
    rw [h2, zero_pow (pow_ne_zero t two_ne_zero)] at hneg
    exact (neg_ne_zero.mpr one_ne_zero) hneg.symm
  have hdvd := ZMod.orderOf_dvd_card_sub_one h0
  rw [hord] at hdvd
  have h2 := hq.two_le
  have := Nat.le_of_dvd (by omega) hdvd
  omega

theorem ternary_data {a c : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 5 ≤ a)
    (ht : c < padicValNat 2 a) (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (bal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q))
    (hdiv : 2 ^ a + 1 ∣ c * ∏ p ∈ S, p) :
    (∃ s ∈ S, s % 3 = 2 ∧ s ∣ 2 ^ (2 ^ padicValNat 2 a) + 1) ∧
      (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization 3 +
        (∑ x ∈ S, (1 + x).factorization 3) =
          c.factorization 3 + (if 3 ∈ S then 1 else 0) := by
  have hc0 : c ≠ 0 := hc.pos.ne'
  have ha0 : a ≠ 0 := by omega
  have ht1 : 1 ≤ padicValNat 2 a := by omega
  obtain ⟨m, hm⟩ : 2 ^ padicValNat 2 a ∣ a := pow_padicValNat_dvd
  have hmodd : Odd m := by
    rcases Nat.even_or_odd m with he | ho
    · exfalso
      apply pow_succ_padicValNat_not_dvd (p := 2) ha0
      obtain ⟨k, hk⟩ := he
      refine ⟨k, ?_⟩
      calc a = 2 ^ padicValNat 2 a * m := hm
        _ = 2 ^ (padicValNat 2 a + 1) * k := by rw [hk, pow_succ]; ring
    · exact ho
  have haeven : Even a := even_iff_two_dvd.mpr
    ((dvd_pow_self 2 (by omega : padicValNat 2 a ≠ 0)).trans pow_padicValNat_dvd)
  have h4 : ∀ k : ℕ, 2 ^ (2 * k) % 3 = 1 := by
    intro k
    rw [pow_mul, Nat.pow_mod]
    norm_num
  have hF3 : (2 ^ (2 ^ padicValNat 2 a) + 1) % 3 = 2 := by
    have e : 2 ^ padicValNat 2 a = 2 * 2 ^ (padicValNat 2 a - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have := h4 (2 ^ (padicValNat 2 a - 1))
    rw [← e] at this
    omega
  obtain ⟨s, hs, hsF, hs3⟩ := exists_prime_two_mod_three _ hF3
  have hs2 : s ≠ 2 := by
    intro h
    have hev : 2 ∣ 2 ^ (2 ^ padicValNat 2 a) := dvd_pow_self 2 (pow_ne_zero _ two_ne_zero)
    rw [h] at hsF
    have := (Nat.dvd_add_iff_right hev).mpr hsF
    omega
  have hsc : c < s := by
    have h1 := fermat_prime_lower hs hs2 hsF
    have h2 := Nat.lt_two_pow_self (n := padicValNat 2 a + 1)
    omega
  have hFa : 2 ^ (2 ^ padicValNat 2 a) + 1 ∣ 2 ^ a + 1 := by
    have h := hmodd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ padicValNat 2 a)) 1
    rwa [one_pow, ← pow_mul, ← hm] at h
  have hsS : s ∈ S := by
    have h1 : s ∣ c * ∏ p ∈ S, p := (hsF.trans hFa).trans hdiv
    have h2 : ¬ s ∣ c := fun h => by
      have := Nat.le_of_dvd hc.pos h
      omega
    obtain ⟨x, hx, hsx⟩ := (hs.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp
      ((hs.dvd_mul.mp h1).resolve_left h2)
    rw [(Nat.prime_dvd_prime_iff_eq hs (hS x hx).1).mp hsx]
    exact hx
  refine ⟨⟨s, hsS, hs3, hsF⟩, ?_⟩
  have h2c : 2 ∉ c.primeFactors := fun h => by
    have := Nat.dvd_of_mem_primeFactors h
    have := Nat.odd_iff.mp hc
    omega
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul (pow_ne_zero _ two_ne_zero) hc0,
      Nat.primeFactors_prime_pow ha0 Nat.prime_two, Finset.insert_eq]
  have hfac : ∀ q, (2 ^ a * c).factorization q =
      (if 2 = q then a else 0) + c.factorization q := by
    intro q
    rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hc0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_apply]
  have hu : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    rw [hpf, Finset.prod_insert h2c]
    congr 1
    · have h0 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
        have := Nat.odd_iff.mp hc
        omega)
      rw [hfac, if_pos rfl, h0, add_zero]
    · refine Finset.prod_congr rfl (fun q hq => ?_)
      have hq2 : 2 ≠ q := fun h => h2c (h ▸ hq)
      rw [hfac, if_neg hq2, zero_add]
  rw [hu] at bal
  have hU0 : (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
  have hA0 : (1 + 2 ^ a) ≠ 0 := by positivity
  have hP0 : (∏ q ∈ S, (1 + q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
  have hQ0 : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hS q hq).1.ne_zero)
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) hc0
  have h3 := congrArg (fun n : ℕ => n.factorization 3) bal
  rw [Nat.factorization_mul (mul_ne_zero hA0 hU0) hP0,
    Nat.factorization_mul hA0 hU0,
    Nat.factorization_mul (mul_ne_zero two_ne_zero hb0) hQ0,
    Nat.factorization_mul two_ne_zero hb0,
    Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hc0] at h3
  simp only [Finsupp.add_apply] at h3
  have hA3 : (1 + 2 ^ a).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨k, hk⟩ := haeven
    have := h4 k
    rw [two_mul, ← hk] at this
    omega
  have h23 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  have h2a3 : (2 ^ a).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.prime_three.dvd_of_dvd_pow h
    omega
  have hsumP : (∏ q ∈ S, (1 + q)).factorization 3 = ∑ x ∈ S, (1 + x).factorization 3 :=
    Nat.factorization_prod_apply (fun q _ => by omega)
  have hsumQ : (∏ q ∈ S, q).factorization 3 = if 3 ∈ S then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun q hq => (hS q hq).1.ne_zero)]
    rw [Finset.sum_congr rfl (fun q hq => by
      rw [(hS q hq).1.factorization, Finsupp.single_apply])]
    exact Finset.sum_ite_eq' S 3 (fun _ => 1)
  rw [hA3, h23, h2a3, hsumP, hsumQ] at h3
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R2.H2 := by
  intro h1 h2 c hc hpow
  have hshift : ∀ s : ℕ, s % 3 = 2 → 1 ≤ (1 + s).factorization 3 := fun s hs =>
    (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp (by omega)
  by_cases h3 : 3 ∣ c
  · by_cases hroom : (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization 3 <
        c.factorization 3
    · obtain ⟨K, T, D, h⟩ := h2 c hc hpow h3 hroom
      refine ⟨K, max T c, D, ?_⟩
      intro a S b u ha h4 hK hT hsub hS bal hdiv p hp r hr hpr hpF hra
      obtain ⟨hTT, hct⟩ := max_lt_iff.mp hT
      obtain ⟨hex, hsum⟩ := ternary_data hc ha hct hS bal hdiv
      have h3S : 3 ∉ S := fun h => (hS 3 h).2 (h3.mul_left _)
      rw [if_neg h3S, add_zero] at hsum
      exact h a S ha h4 hK hTT hsub hS bal hdiv hsum hex p hp r hr hpr hpF hra
    · refine ⟨0, c, 0, ?_⟩
      intro a S b u ha _ _ hT _ hS bal hdiv
      obtain ⟨⟨s, hs, hs3, _⟩, hsum⟩ := ternary_data hc ha hT hS bal hdiv
      have h3S : 3 ∉ S := fun h => (hS 3 h).2 (h3.mul_left _)
      rw [if_neg h3S, add_zero] at hsum
      have hle : (1 + s).factorization 3 ≤ ∑ x ∈ S, (1 + x).factorization 3 :=
        Finset.single_le_sum (f := fun x => (1 + x).factorization 3) (fun _ _ => Nat.zero_le _) hs
      have := hshift s hs3
      omega
  · have hc3 : c.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h3
    by_cases hfree : ∀ q ∈ c.primeFactors, q % 3 = 2 → Even (c.factorization q)
    · obtain ⟨K, T, D, h⟩ := h1 c hc hpow h3 hfree
      refine ⟨K, max T c, D, ?_⟩
      intro a S b u ha h4 hK hT hsub hS bal hdiv p hp r hr hpr hpF hra
      obtain ⟨hTT, hct⟩ := max_lt_iff.mp hT
      obtain ⟨⟨s, hs, hs3, hsF⟩, hsum⟩ := ternary_data hc ha hct hS bal hdiv
      have hle : (1 + s).factorization 3 ≤ ∑ x ∈ S, (1 + x).factorization 3 :=
        Finset.single_le_sum (f := fun x => (1 + x).factorization 3) (fun _ _ => Nat.zero_le _) hs
      have h1s := hshift s hs3
      have h3S : 3 ∈ S := by
        by_contra hn
        rw [if_neg hn] at hsum
        omega
      rw [if_pos h3S, hc3] at hsum
      have h9 : ¬ 9 ∣ s + 1 := by
        intro h9
        have h' : 3 ^ 2 ∣ 1 + s := by
          rw [add_comm]
          simpa using h9
        have := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp h'
        omega
      have huniq : ∀ x ∈ S, x % 3 = 2 → x = s := by
        intro x hx hx3
        by_contra hne
        have hpair : ({x, s} : Finset ℕ) ⊆ S := by
          intro y hy
          rw [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hx
          · exact hs
        have h2le := Finset.sum_le_sum_of_subset (f := fun x => (1 + x).factorization 3) hpair
        rw [Finset.sum_pair hne] at h2le
        have := hshift x hx3
        omega
      exact h a S ha h4 hK hTT hsub hS bal hdiv h3S ⟨s, hs, hs3, hsF, h9, huniq⟩
        p hp r hr hpr hpF hra
    · refine ⟨0, c, 0, ?_⟩
      intro a S b u ha _ _ hT _ hS bal hdiv
      obtain ⟨⟨s, hs, hs3, _⟩, hsum⟩ := ternary_data hc ha hT hS bal hdiv
      push Not at hfree
      obtain ⟨q, hq, hq3, hodd⟩ := hfree
      rw [Nat.not_even_iff_odd] at hodd
      have h3U : 3 ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
        refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hq)
        have h := hodd.nat_add_dvd_pow_add_pow q 1
        rw [one_pow, add_comm (q ^ c.factorization q)] at h
        exact (show 3 ∣ q + 1 by omega).trans h
      have hU : 1 ≤ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization 3 :=
        (Nat.prime_three.dvd_iff_one_le_factorization
          (Finset.prod_ne_zero_iff.mpr (fun q _ => by omega))).mp h3U
      have hle : (1 + s).factorization 3 ≤ ∑ x ∈ S, (1 + x).factorization 3 :=
        Finset.single_le_sum (f := fun x => (1 + x).factorization 3) (fun _ _ => Nat.zero_le _) hs
      have h1s := hshift s hs3
      have hite : (if 3 ∈ S then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R2_H2_R1
