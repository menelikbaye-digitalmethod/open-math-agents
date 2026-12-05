import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.

/-! Proof of Erdos1052 leaf via Pocklington primality and squarefree contradiction. -/

namespace OMA.Pocklington488

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

private def q0 (a e m : ℕ) : ℕ :=
  if m = 0 then 0 else go (a % m) e 1
where
  go (base exp acc : ℕ) : ℕ :=
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then (acc * base) % m else acc
      go ((base * base) % m) (exp / 2) acc'
  termination_by exp

private lemma q1 (m : ℕ) (base exp acc : ℕ) :
    q0.go m base exp acc ≡ acc * base ^ exp [MOD m] := by
  induction exp using Nat.strong_induction_on generalizing base acc with
  | h e ih =>
    unfold q0.go
    split_ifs with he0 hodd
    · subst he0
      simp [Nat.ModEq]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      have h1 := ih (e / 2) hlt ((base * base) % m) ((acc * base) % m)
      have h2 : (acc * base) % m * ((base * base) % m) ^ (e / 2) ≡
          (acc * base) * (base * base) ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
      have h3 : (acc * base) * (base * base) ^ (e / 2) = acc * base ^ e := by
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [hdecomp, pow_succ, pow_mul, sq]
        ring
      exact h1.trans (h3 ▸ h2)
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      have h1 := ih (e / 2) hlt ((base * base) % m) acc
      have h2 : acc * ((base * base) % m) ^ (e / 2) ≡ acc * (base * base) ^ (e / 2) [MOD m] :=
        Nat.ModEq.mul_left acc ((Nat.mod_modEq _ _).pow _)
      have h3 : acc * (base * base) ^ (e / 2) = acc * base ^ e := by
        have hdecomp : e = 2 * (e / 2) := by omega
        conv_rhs => rw [hdecomp, pow_mul, sq]
      exact h1.trans (h3 ▸ h2)

private lemma q2 (m : ℕ) (hm : 0 < m) (base exp acc : ℕ) (hacc : acc < m) :
    q0.go m base exp acc < m := by
  induction exp using Nat.strong_induction_on generalizing base acc with
  | h e ih =>
    unfold q0.go
    split_ifs with he0 hodd
    · exact hacc
    · exact ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide))
        ((base * base) % m) ((acc * base) % m) (Nat.mod_lt _ hm)
    · exact ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide))
        ((base * base) % m) acc hacc

private lemma q3 (a e m : ℕ) (hm : 1 < m) :
    q0 a e m = a ^ e % m := by
  have hm0 : m ≠ 0 := by omega
  have hmpos : 0 < m := by omega
  unfold q0
  rw [if_neg hm0]
  have hlt : q0.go m (a % m) e 1 < m := q2 m hmpos (a % m) e 1 hm
  have hmeq : q0.go m (a % m) e 1 ≡ a ^ e [MOD m] := by
    have h1 := q1 m (a % m) e 1
    rw [one_mul] at h1
    exact h1.trans ((Nat.mod_modEq a m).pow e)
  rw [← Nat.mod_eq_of_lt hlt]
  exact hmeq

private lemma q4 {d p : ℕ} (hp : 1 < p)
    (h : q0 2 d p = p - 1) : p ∣ 2 ^ d + 1 := by
  have hmod : 2 ^ d % p = p - 1 := by rwa [← q3 2 d p hp]
  have h1 : (2 ^ d + 1) % p = 0 := by
    rw [Nat.add_mod, hmod]
    have : p - 1 + 1 % p = p := by rw [Nat.mod_eq_of_lt hp]; omega
    rw [this, Nat.mod_self]
  exact Nat.dvd_of_mod_eq_zero h1

private lemma q5 {m d : ℕ} (hmd : m % (2 * d) = d) :
    2 ^ d + 1 ∣ 2 ^ m + 1 := by
  have hm : m = d * (2 * (m / (2 * d)) + 1) := by have hdm := Nat.div_add_mod m (2 * d); linarith
  rw [hm, pow_mul]
  have hodd : Odd (2 * (m / (2 * d)) + 1) := ⟨m / (2 * d), rfl⟩
  simpa using hodd.nat_add_dvd_pow_add_pow (2 ^ d) 1

private def q6 (L : List (ℕ × ℕ)) : ℕ :=
  L.foldr (fun qe acc => qe.1 ^ qe.2 * acc) 1

private lemma q7 (L : List (ℕ × ℕ)) (hL : ∀ qe ∈ L, qe.1.Prime)
    (r : ℕ) (hr : r.Prime) (hdvd : r ∣ q6 L) :
    ∃ qe ∈ L, qe.1 = r := by
  induction L with
  | nil =>
    simp [q6] at hdvd
    exact absurd hdvd hr.ne_one
  | cons hd tl ih =>
    simp only [q6, List.foldr_cons] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · have hhd : hd.1.Prime := hL hd (List.mem_cons_self ..)
      have hr1 : r ∣ hd.1 := hr.dvd_of_dvd_pow h1
      have heq : hd.1 = r := ((Nat.prime_dvd_prime_iff_eq hr hhd).mp hr1).symm
      exact ⟨hd, List.mem_cons_self .., heq⟩
    · obtain ⟨qe, hmem, heq⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) h2
      exact ⟨qe, List.mem_cons_of_mem _ hmem, heq⟩

private lemma q8 (N a : ℕ) (L : List (ℕ × ℕ))
    (hN : 1 < N)
    (hL : ∀ qe ∈ L, qe.1.Prime)
    (hFdvd : q6 L ∣ N - 1)
    (hF2 : N < q6 L * q6 L)
    (ha1 : q0 a (N - 1) N = 1)
    (hag : ∀ qe ∈ L, 1 < q0 a ((N - 1) / qe.1) N ∧
      Nat.gcd (q0 a ((N - 1) / qe.1) N - 1) N = 1) :
    N.Prime := by
  by_contra hnot
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hp2 : p * p ≤ N := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnot
  have hFlt : p < q6 L := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  set x : ZMod p := (a : ZMod p)
  have hpow1 : a ^ (N - 1) % N = 1 := by rwa [← q3 a (N - 1) N hN]
  have hxpow : x ^ (N - 1) = 1 := by
    have hmod : a ^ (N - 1) % p = 1 := by
      have h1 : (a ^ (N - 1) % N) % p = a ^ (N - 1) % p := Nat.mod_mod_of_dvd _ hpN
      rw [hpow1, Nat.mod_eq_of_lt hp.one_lt] at h1
      exact h1.symm
    have hcast : ((a ^ (N - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', hmod, Nat.mod_eq_of_lt hp.one_lt]
    simpa [x] using hcast
  have hN1pos : 0 < N - 1 := Nat.sub_pos_of_lt hN
  have hxne : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow hN1pos.ne'] at hxpow
    exact zero_ne_one hxpow
  set d := orderOf x
  have hdpos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨N - 1, hN1pos, hxpow⟩)
  have hdN1 : d ∣ N - 1 := orderOf_dvd_of_pow_eq_one hxpow
  have hdp1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hxne)
  have hFd : q6 L ∣ d := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q k hq hqk
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hqF : q ∣ q6 L := (dvd_pow_self q hk0).trans hqk
      obtain ⟨qe, hqemem, hqeq⟩ := q7 L hL q hq hqF
      have hqN1 : q ^ k ∣ N - 1 := hqk.trans hFdvd
      have hk_le : k ≤ (N - 1).factorization q :=
        (hq.pow_dvd_iff_le_factorization hN1pos.ne').mp hqN1
      suffices hle_d : (N - 1).factorization q ≤ d.factorization q by
        exact (hq.pow_dvd_iff_le_factorization hdpos.ne').mpr (hk_le.trans hle_d)
      by_contra hlt_d
      push Not at hlt_d
      have hd_dvd_div : d ∣ (N - 1) / q := by
        have hq_dvd_N1 : q ∣ N - 1 := hqF.trans hFdvd
        have hdiv0 : (N - 1) / q ≠ 0 :=
          (Nat.div_pos (Nat.le_of_dvd hN1pos hq_dvd_N1) hq.pos).ne'
        rw [← Nat.factorization_le_iff_dvd hdpos.ne' hdiv0]
        intro r
        have hfac_div : ((N - 1) / q).factorization r =
            (N - 1).factorization r - q.factorization r := by
          rw [Nat.factorization_div hq_dvd_N1]
          rfl
        rw [hfac_div]
        have hd_le_N1 : d.factorization r ≤ (N - 1).factorization r :=
          ((Nat.factorization_le_iff_dvd hdpos.ne' hN1pos.ne').mpr hdN1) r
        by_cases hrq : r = q
        · subst hrq
          rw [hq.factorization_self]
          omega
        · rw [hq.factorization, Finsupp.single_eq_of_ne hrq]
          omega
      have hxdiv : x ^ ((N - 1) / q) = 1 := by
        obtain ⟨t, ht⟩ := hd_dvd_div
        rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
      set r := q0 a ((N - 1) / q) N
      have hr_eq : r = a ^ ((N - 1) / q) % N := q3 a ((N - 1) / q) N hN
      have hrg : 1 < r ∧ Nat.gcd (r - 1) N = 1 := by
        have := hag qe hqemem
        rwa [hqeq] at this
      have hr_mod_p : r ≡ 1 [MOD p] := by
        have h1 : r % p = a ^ ((N - 1) / q) % p := by
          rw [hr_eq]
          exact Nat.mod_mod_of_dvd _ hpN
        have h2 : ((a ^ ((N - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          simpa [x] using hxdiv
        have h3 : a ^ ((N - 1) / q) % p = 1 % p := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
        exact h1.trans h3
      have hp_dvd_r1 : p ∣ r - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hr_mod_p.symm
      have hp_dvd_gcd : p ∣ Nat.gcd (r - 1) N := Nat.dvd_gcd hp_dvd_r1 hpN
      rw [hrg.2] at hp_dvd_gcd
      exact hp.ne_one (Nat.dvd_one.mp hp_dvd_gcd)
  have hFle : q6 L ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hFd.trans hdp1)
  omega

private lemma q9 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hd : q ∣ (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1)) :
    q ∈ P := by
  rw [E] at hd
  have hc2 : Nat.Coprime q (2 ^ (m + 1)) :=
    (hq.coprime_iff_not_dvd.mpr fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)).pow_right _
  have hc3 : Nat.Coprime q (3 ^ e) :=
    (hq.coprime_iff_not_dvd.mpr fun h => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)).pow_right _
  have hdP : q ∣ ∏ p ∈ P, p := (hc2.mul_right hc3).dvd_of_dvd_mul_left hd
  obtain ⟨r, hrP, hqr⟩ := (hq.prime.dvd_finsetProd_iff id).mp hdP
  have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hP r hrP).1).mp hqr
  exact heq ▸ hrP

private lemma q10 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hsq : q * q ∣ (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1)) :
    False := by
  have hqP : q ∈ P := q9 hP E hq hq2 hq3 ((dvd_mul_right q q).trans hsq)
  rw [E] at hsq
  have hc2 : Nat.Coprime (q * q) (2 ^ (m + 1)) :=
    ((hq.coprime_iff_not_dvd.mpr fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)).mul_left
      (hq.coprime_iff_not_dvd.mpr fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))).pow_right _
  have hc3 : Nat.Coprime (q * q) (3 ^ e) :=
    ((hq.coprime_iff_not_dvd.mpr fun h => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)).mul_left
      (hq.coprime_iff_not_dvd.mpr fun h => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h))).pow_right _
  have hdP : q * q ∣ ∏ p ∈ P, p := (hc2.mul_right hc3).dvd_of_dvd_mul_left hsq
  rw [← Finset.mul_prod_erase P (fun p => p) hqP] at hdP
  have hdErase : q ∣ ∏ p ∈ P.erase q, p := (mul_dvd_mul_iff_left hq.ne_zero).mp hdP
  obtain ⟨r, hrE, hqr⟩ := (hq.prime.dvd_finsetProd_iff id).mp hdErase
  have hrP : r ∈ P := Finset.mem_of_mem_erase hrE
  have hrne : r ≠ q := Finset.ne_of_mem_erase hrE
  have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hP r hrP).1).mp hqr
  exact hrne heq.symm

private lemma q11 {n e : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = e) (hepos : 0 < e) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
    let m := padicValNat 2 n
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
    (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he, ha] at E
  exact ⟨hP, E⟩

private lemma q12 {P : Finset ℕ} {a b : ℕ} (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) :
    (a + 1) * (b + 1) ∣ ∏ p ∈ P, (p + 1) := by
  have hsub : ({a, b} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h1 : ∏ p ∈ ({a, b} : Finset ℕ), (p + 1) = (a + 1) * (b + 1) := by
    rw [Finset.prod_pair hne]
  rw [← h1]
  exact Finset.prod_dvd_prod_of_subset _ P (fun p => p + 1) hsub


private def q13 : ℕ := 10272247
private def q14 : List (ℕ × ℕ) := [(2, 1), (3, 1), (83, 1), (20627, 1)]
private lemma q15 : Nat.Prime q13 := by
  refine q8 q13 3 q14 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q14, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [q14, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private def q16 : ℕ := 41088989
private def q17 : List (ℕ × ℕ) := [(2, 2), (10272247, 1)]
private lemma q18 : Nat.Prime q16 := by
  refine q8 q16 2 q17 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q17, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact q15
  · intro qe h
    simp only [q17, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private def q19 : ℕ := 23913791599
private def q20 : List (ℕ × ℕ) := [(2, 1), (3, 1), (97, 1), (41088989, 1)]
private lemma q21 : Nat.Prime q19 := by
  refine q8 q19 3 q20 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q20, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact q18
  · intro qe h
    simp only [q20, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private def q22 : ℕ := 30003977429
private def q23 : List (ℕ × ℕ) := [(2, 2), (107, 1), (1051, 1)]
private lemma q24 : Nat.Prime q22 := by
  refine q8 q22 2 q23 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q23, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [q23, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def q25 : ℕ := 11795239
private def q26 : List (ℕ × ℕ) := [(2, 1), (3, 2), (7, 1), (13, 1), (19, 1)]
private lemma q27 : Nat.Prime q25 := by
  refine q8 q25 6 q26 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q26, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [q26, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def q28 : ℕ := 39654649898881
private def q29 : List (ℕ × ℕ) := [(2, 7), (3, 1), (5, 1), (17, 1), (103, 1), (11795239, 1)]
private lemma q30 : Nat.Prime q28 := by
  refine q8 q28 11 q29 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q29, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact q27
  · intro qe h
    simp only [q29, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def q31 : ℕ := 406910649418155548474076559
private def q32 : List (ℕ × ℕ) := [(2, 1), (3, 2), (19, 1), (30003977429, 1), (39654649898881, 1)]
private lemma q33 : Nat.Prime q31 := by
  refine q8 q31 3 q32 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q32, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact q24
    · exact q30
  · intro qe h
    simp only [q32, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def q34 : ℕ := 1035817877926014488587133818491976759389034764353
private def q35 : List (ℕ × ℕ) := [(2, 6), (23, 1), (29, 1), (61, 1), (40879, 1), (23913791599, 1), (406910649418155548474076559, 1)]
private lemma q36 : Nat.Prime q34 := by
  refine q8 q34 3 q35 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q35, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact q21
    · exact q33
  · intro qe h
    simp only [q35, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def q37 : ℕ := 29039512946627
private def q38 : List (ℕ × ℕ) := [(2, 1), (7, 1), (13, 2), (7043, 1)]
private lemma q39 : Nat.Prime q37 := by
  refine q8 q37 2 q38 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q38, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [q38, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private def q40 : ℕ := 34905874893880942231853
private def q41 : List (ℕ × ℕ) := [(2, 2), (11, 1), (13, 1), (20327, 1), (22739, 1)]
private lemma q42 : Nat.Prime q40 := by
  refine q8 q40 2 q41 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q41, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [q41, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def q43 : ℕ := 981624360245576690649742817048370330199387
private def q44 : List (ℕ × ℕ) := [(2, 1), (3, 1), (103, 1), (1567, 1), (29039512946627, 1), (34905874893880942231853, 1)]
private lemma q45 : Nat.Prime q43 := by
  refine q8 q43 2 q44 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q44, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact q39
    · exact q42
  · intro qe h
    simp only [q44, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def q46 : ℕ := 151170151477818810360060393825449030850705599
private def q47 : List (ℕ × ℕ) := [(2, 1), (7, 1), (11, 1), (981624360245576690649742817048370330199387, 1)]
private lemma q48 : Nat.Prime q46 := by
  refine q8 q46 11 q47 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q47, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact q45
  · intro qe h
    simp only [q47, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private def q49 : ℕ := 172636312987669081431188969748662793231505794059
private def q50 : List (ℕ × ℕ) := [(2, 1), (571, 1), (151170151477818810360060393825449030850705599, 1)]
private lemma q51 : Nat.Prime q49 := by
  refine q8 q49 2 q50 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q50, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact q48
  · intro qe h
    simp only [q50, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def q52 : ℕ := 2030299
private def q53 : List (ℕ × ℕ) := [(2, 1), (3, 1), (338383, 1)]
private lemma q54 : Nat.Prime q52 := by
  refine q8 q52 2 q53 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q53, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [q53, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def q55 : ℕ := 128729044789
private def q56 : List (ℕ × ℕ) := [(2, 2), (3, 1), (43, 1), (1723, 1)]
private lemma q57 : Nat.Prime q55 := by
  refine q8 q55 2 q56 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q56, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [q56, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private def q58 : ℕ := 1544748537469
private def q59 : List (ℕ × ℕ) := [(2, 2), (3, 1), (128729044789, 1)]
private lemma q60 : Nat.Prime q58 := by
  refine q8 q58 2 q59 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q59, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact q57
  · intro qe h
    simp only [q59, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def q61 : ℕ := 397523845063
private def q62 : List (ℕ × ℕ) := [(2, 1), (3, 2), (173, 1), (521, 1)]
private lemma q63 : Nat.Prime q61 := by
  refine q8 q61 5 q62 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q62, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [q62, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private def q64 : ℕ := 50781286063727873
private def q65 : List (ℕ × ℕ) := [(2, 8), (499, 1), (397523845063, 1)]
private lemma q66 : Nat.Prime q64 := by
  refine q8 q64 3 q65 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q65, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact q63
  · intro qe h
    simp only [q65, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def q67 : ℕ := 2628107
private def q68 : List (ℕ × ℕ) := [(2, 1), (13, 1), (101081, 1)]
private lemma q69 : Nat.Prime q67 := by
  refine q8 q67 2 q68 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q68, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [q68, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def q70 : ℕ := 159342127411
private def q71 : List (ℕ × ℕ) := [(2, 1), (3, 1), (5, 1), (43, 1), (47, 1), (2628107, 1)]
private lemma q72 : Nat.Prime q70 := by
  refine q8 q70 2 q71 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q71, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact q69
  · intro qe h
    simp only [q71, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def q73 : ℕ := 439465587399539
private def q74 : List (ℕ × ℕ) := [(2, 1), (7, 1), (197, 1), (159342127411, 1)]
private lemma q75 : Nat.Prime q73 := by
  refine q8 q73 6 q74 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q74, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact q72
  · intro qe h
    simp only [q74, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private def q76 : ℕ := 1051271418580174672049443
private def q77 : List (ℕ × ℕ) := [(2, 1), (3, 1), (7, 1), (13, 1), (1373, 1), (3191, 1), (439465587399539, 1)]
private lemma q78 : Nat.Prime q76 := by
  refine q8 q76 2 q77 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q77, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact q75
  · intro qe h
    simp only [q77, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def q79 : ℕ := 3002073757428777382273857922385512797763792723266417656025021527116989779952950182556537541850817
private def q80 : List (ℕ × ℕ) := [(2, 6), (61, 1), (10559, 1), (66949, 1), (2030299, 1), (1544748537469, 1), (50781286063727873, 1), (1051271418580174672049443, 1)]
private lemma q81 : Nat.Prime q79 := by
  refine q8 q79 3 q80 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [q80, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact q54
    · exact q60
    · exact q66
    · exact q78
  · intro qe h
    simp only [q80, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private lemma q82 {n e : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = e) (hepos : 0 < e)
    (hmod : padicValNat 2 n % 976 = 488) : False := by
  obtain ⟨hP, E⟩ := q11 h hiff he hepos
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  set m := padicValNat 2 n
  have h2m : 2 ^ 488 + 1 ∣ 2 ^ m + 1 := q5 hmod
  have hmem_succ : ∀ {p q : ℕ}, p ∈ P → q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → q ∈ P :=
    fun hpP hq hq2 hq3 hqp => q9 hP E hq hq2 hq3
      ((hqp.trans (Finset.dvd_prod_of_mem (fun r => r + 1) hpP)).trans (dvd_mul_left _ _))
  have hp49_dvd : q34 ∣ 2 ^ 488 + 1 :=
    q4 (by decide) (by decide +kernel)
  have hp97_dvd : q79 ∣ 2 ^ 488 + 1 :=
    q4 (by decide) (by decide +kernel)
  have hp49_P : q34 ∈ P :=
    q9 hP E q36 (by decide) (by decide)
      (((hp49_dvd.trans h2m).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
  have hp97_P : q79 ∈ P :=
    q9 hP E q81 (by decide) (by decide)
      (((hp97_dvd.trans h2m).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
  have hp48_P : q49 ∈ P :=
    hmem_succ hp49_P q51 (by decide) (by decide) (by decide +kernel)
  have h79_P : 79 ∈ P :=
    hmem_succ hp97_P (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h5_48 : 5 ∣ q49 + 1 := by decide +kernel
  have h5_79 : 5 ∣ 79 + 1 := by norm_num
  have h5sq : 5 * 5 ∣ (q49 + 1) * (79 + 1) := mul_dvd_mul h5_48 h5_79
  have hprod : (q49 + 1) * (79 + 1) ∣ ∏ p ∈ P, (p + 1) :=
    q12 hp48_P h79_P (by decide)
  exact q10 hP E (by norm_num) (by decide) (by decide)
    ((h5sq.trans hprod).trans (dvd_mul_left _ _))

end OMA.Pocklington488

theorem q83 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, fun n h hiff he => ?_⟩
  intros
  exact False.elim (OMA.Pocklington488.q82 h hiff he (by norm_num) (by assumption))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  obtain ⟨A, hA⟩ := q83
  refine ⟨A, fun n h hiff he h16 h262 hd _ _ h976 h944 h48 h848 => ?_⟩
  exact hA n h hiff he h16 h262 hd h976
    (fun _ _ => False.elim (OMA.Pocklington488.q82 h hiff he (by norm_num) h976))
    h944 h48 h848
