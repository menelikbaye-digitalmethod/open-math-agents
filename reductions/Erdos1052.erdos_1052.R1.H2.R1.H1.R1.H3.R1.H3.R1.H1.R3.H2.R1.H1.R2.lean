import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1
import Mathlib

/-! Splits `H1` of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R3.H2.R1` by the cofactor
`k` modulo 12 (`k = 4`, `16 ≤ k ∧ k % 12 = 4`, and `k % 12 = 10`) while packing proved structural
invariants: `2 ≤ a`, uniqueness of `q`'s supplier, Fermat forcing (`5, 257, 641`), shared binary-parity
prime `c ∈ S` with `4 ∣ c - 1`, exact 2-adic valuation accounting (`v₂(1 + p^e) = v₂(k)` and
`ω(n) ≤ a + 1`, improved to `ω(n) ≤ a` when `4 ∣ k`), a forced repeated prime `r ∣ k / 2` when
`k % 12 = 10`, and a QR-acyclic odd-exponent supplier `r` of `p` when `4 ∣ k`. -/

-- Credit: @joshuadc11

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3 prod_eq_two_mul prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod two_dvd_of_isUnitaryPerfect
  five_dvd_two_pow_add_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src
  fact_pos fact2_eq pmod_two_even pmod_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1 (mem_S_of)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3 (two_order)

lemma two_le_a {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n % 2 = 0) :
    2 ≤ padicValNat 2 n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2n : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have hpos : 0 < n.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hn0 h2n
  rw [Nat.factorization_def n Nat.prime_two] at hpos
  omega

lemma unique_supplier_q {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 2 = 0)
    (hqm : q ∈ n.primeFactors) (hq1 : n.factorization q = 1)
    (hpm : p ∈ n.primeFactors) (hp3 : p % 3 = 1)
    (hpd : q ∣ 1 + p ^ n.factorization p) :
    ¬ q ∣ 2 ^ padicValNat 2 n + 1 ∧
    ∀ r ∈ n.primeFactors, r ≠ p → ¬ q ∣ 1 + r ^ n.factorization r := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hq2 : q ≠ 2 := by
    rintro rfl
    rw [Nat.factorization_def n Nat.prime_two] at hq1
    omega
  have hn0 : n ≠ 0 := hn.2.ne'
  have huniq : ∀ r ∈ n.primeFactors, r ≠ p → ¬ q ∣ 1 + r ^ n.factorization r := by
    intro r hrm hrp hrd
    have hsub : ({r, p} : Finset ℕ) ⊆ n.primeFactors := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    have hprod := Finset.prod_dvd_prod_of_subset ({r, p} : Finset ℕ) n.primeFactors
      (fun t : ℕ => 1 + t ^ n.factorization t) hsub
    rw [Finset.prod_pair hrp, prod_eq_two_mul hn] at hprod
    have hdiv : q ^ 2 ∣ 2 * n := by
      rw [pow_two]
      exact (Nat.mul_dvd_mul hrd hpd).trans hprod
    have hqsq : q ^ 2 ∣ n :=
      ((Nat.coprime_primes hqp Nat.prime_two).mpr hq2).pow_left 2 |>.dvd_of_dvd_mul_left hdiv
    have hge : 2 ≤ n.factorization q := (hqp.pow_dvd_iff_le_factorization hn0).mp hqsq
    omega
  refine ⟨?_, huniq⟩
  have h2m : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
  have h2p : (2 : ℕ) ≠ p := by omega
  intro hqd
  apply huniq 2 h2m h2p
  rwa [Nat.factorization_def n Nat.prime_two, add_comm]

lemma fermat_forcing {n q : ℕ} {S : Finset ℕ}
    (ha : padicValNat 2 n % 2 = 0)
    (hq1 : n.factorization q = 1)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hcs : ∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S)
    (hn0 : n ≠ 0) :
    (padicValNat 2 n % 4 = 2 → 5 ∈ S ∧ q ≠ 5) ∧
    (q = 5 → 4 ∣ padicValNat 2 n) ∧
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) ∧
    (padicValNat 2 n % 64 = 32 → 641 ∈ S) := by
  have h42 : padicValNat 2 n % 4 = 2 → 5 ∈ S ∧ q ≠ 5 := by
    intro hmod
    have h5d : 5 ∣ 2 ^ padicValNat 2 n + 1 := five_dvd_two_pow_add_one hmod
    have h5S : 5 ∈ S := hcs 5 (by norm_num) (by norm_num) h5d
    refine ⟨h5S, ?_⟩
    rintro rfl
    have h5sq : 5 ^ 2 ∣ n := ((hS 5).mp h5S).2.2
    have hge : 2 ≤ n.factorization 5 := ((by norm_num : Nat.Prime 5).pow_dvd_iff_le_factorization hn0).mp h5sq
    omega
  refine ⟨h42, ?_, ?_, ?_⟩
  · rintro rfl
    by_contra hnd
    have hmod : padicValNat 2 n % 4 = 2 := by omega
    exact (h42 hmod).2 rfl
  · intro hmod
    have hd : 1 + 2 ^ 8 ∣ 1 + 2 ^ padicValNat 2 n :=
      one_add_pow_dvd_of_odd_mul (by omega : padicValNat 2 n % (2 * 8) = 8)
    have h257 : 257 ∣ 2 ^ padicValNat 2 n + 1 := by
      simpa [add_comm] using (calc (257 : ℕ) = 1 + 2 ^ 8 := by norm_num
        _ ∣ 1 + 2 ^ padicValNat 2 n := hd)
    exact hcs 257 (by norm_num) (by norm_num) h257
  · intro hmod
    have hd : 1 + 2 ^ 32 ∣ 1 + 2 ^ padicValNat 2 n :=
      one_add_pow_dvd_of_odd_mul (by omega : padicValNat 2 n % (2 * 32) = 32)
    have h641 : 641 ∣ 2 ^ padicValNat 2 n + 1 := by
      simpa [add_comm] using (calc (641 : ℕ) ∣ 1 + 2 ^ 32 := by norm_num
        _ ∣ 1 + 2 ^ padicValNat 2 n := hd)
    exact hcs 641 (by norm_num) (by norm_num) h641

private lemma parity_prime {b : ℕ} (hb : b % 3 = 2) :
    ∃ c ∈ b.primeFactors, c % 3 = 2 ∧ b.factorization c % 2 = 1 := by
  by_contra! no
  have unit (p : ℕ) (m : p ∈ b.primeFactors) : p ^ b.factorization p % 3 = 1 := by
    have nz : p % 3 ≠ 0 := by
      intro h
      exact (show ¬ 3 ∣ b from fun d => by have := Nat.mod_eq_zero_of_dvd d; omega)
        ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors m))
    by_cases one : p % 3 = 1
    · exact pmod_one one
    · have two : p % 3 = 2 := by omega
      have := no p m two
      exact pmod_two_even two (by omega)
  have h : (∏ p ∈ b.primeFactors, p ^ b.factorization p) % 3 = 1 := by
    rw [Finset.prod_nat_mod, Finset.prod_congr rfl unit, Finset.prod_const_one]
    decide
  rw [prod_primeFactors_pow_self (by omega : b ≠ 0)] at h
  omega

lemma shared_binary_prime {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : padicValNat 2 n % 2 = 0)
    (hq1 : n.factorization q = 1)
    (huniq : ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q)
    (hcs : ∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) :
    ∃ c ∈ S, c % 3 = 2 ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c - 1 ∧
      (2 ^ padicValNat 2 n + 1).factorization c % 2 = 1 ∧
      ∃ r ∈ n.primeFactors, 3 < r ∧ r ≠ c ∧ (1 + r ^ n.factorization r).factorization c % 2 = 1 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha2 : 2 ≤ padicValNat 2 n := two_le_a hn ha
  let b := 2 ^ padicValNat 2 n + 1
  have bm : b % 3 = 2 := by
    have := pmod_two_even (q := 2) (by decide) ha
    dsimp [b]; omega
  obtain ⟨c, cb, c3, odd⟩ := parity_prime bm
  have cp : c.Prime := Nat.prime_of_mem_primeFactors cb
  have cd : c ∣ b := Nat.dvd_of_mem_primeFactors cb
  have c2 : c ≠ 2 := by
    rintro rfl
    have h2d : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right h2d).mp cd)
  have hc4 : 4 ∣ c - 1 :=
    two_order cp c2 (by omega) (by simpa [b, add_comm] using cd) 1 (Nat.dvd_of_mod_eq_zero ha)
  have hcS : c ∈ S := hcs c cp c3 cd
  have hcsq : c ^ 2 ∣ n := ((hS c).mp hcS).2.2
  have hcn : c ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨cp, (dvd_pow_self c (by decide : 2 ≠ 0)).trans hcsq, hn0⟩
  have hge2 : 2 ≤ n.factorization c := (cp.pow_dvd_iff_le_factorization hn0).mp hcsq
  have hce : n.factorization c % 2 = 0 := by
    by_contra hodd
    have hcq : c = q := huniq c hcn c3 (by omega)
    rw [hcq, hq1] at hge2
    omega
  have two : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
  have cnd : ¬ c ∣ 2 := fun d => c2 ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp d)
  let v := fun r : ℕ => (1 + r ^ n.factorization r).factorization c
  have budget : (∑ r ∈ n.primeFactors, v r) = n.factorization c := by
    have e := congrArg (fun x : ℕ => x.factorization c) (prod_eq_two_mul hn)
    simp only [Nat.factorization_prod (fun r (_ : r ∈ n.primeFactors) => by positivity :
        ∀ r ∈ n.primeFactors, 1 + r ^ n.factorization r ≠ 0), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : 2 ≠ 0) hn0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd cnd, zero_add] at e
    exact e
  have v2 : v 2 = b.factorization c := by
    simp [v, b, Nat.factorization_def n Nat.prime_two, add_comm]
  rw [← Finset.add_sum_erase _ _ two, v2] at budget
  have hsum_odd : (∑ r ∈ n.primeFactors.erase 2, v r) % 2 = 1 := by omega
  have other : ∃ r ∈ n.primeFactors.erase 2, v r % 2 = 1 := by
    by_contra! no
    have hev : (∑ r ∈ n.primeFactors.erase 2, v r) % 2 = 0 := by
      rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun r hr => show v r % 2 = 0 by
        have := no r hr; omega), Finset.sum_const_zero]
      decide
    omega
  obtain ⟨r, rm, ro⟩ := other
  obtain ⟨r2, rf⟩ := Finset.mem_erase.mp rm
  have rd : c ∣ 1 + r ^ n.factorization r := Nat.dvd_of_factorization_pos (by omega : v r ≠ 0)
  have r3 : r ≠ 3 := by
    rintro rfl
    rw [h3, pow_one] at rd
    have h4 : c ∣ 2 * 2 := rd
    exact (cp.dvd_mul.mp h4).elim cnd cnd
  have rc : r ≠ c := by
    rintro rfl
    have he := fact_pos rf
    have hdiv : r ∣ r ^ n.factorization r := dvd_pow_self r (by omega)
    exact cp.not_dvd_one ((Nat.dvd_add_left hdiv).mp rd)
  have hrp := Nat.prime_of_mem_primeFactors rf
  have hr3gt : 3 < r := by
    have := hrp.two_le
    omega
  exact ⟨c, hcS, c3, hce, hc4, odd, r, rf, hr3gt, rc, ro⟩

lemma two_val_one_add_pow_of_odd {p e : ℕ} (hp : p % 2 = 1) (he : e % 2 = 1) :
    (1 + p ^ e).factorization 2 = (p + 1).factorization 2 := by
  obtain ⟨Q, hQ, hQm⟩ := exists_quot_mod (z := p) (Nat.odd_iff.mpr he)
  have h2p : 2 ∣ p + 1 := by omega
  have hQ2 : Q % 2 = 1 := by
    have hmod := Nat.ModEq.of_dvd h2p hQm
    unfold Nat.ModEq at hmod
    omega
  have hQ0 : Q ≠ 0 := by omega
  have hp0 : p + 1 ≠ 0 := by omega
  have hQfac : Q.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => by omega)
  rw [hQ, Nat.factorization_mul hp0 hQ0, Finsupp.add_apply, hQfac, add_zero]

lemma p_pow_v2_eq_k {p q k e : ℕ} (hq : q % 2 = 1) (he : e % 2 = 1)
    (hpk : p + 1 = q * k) (hk6 : k % 6 = 4) :
    (1 + p ^ e).factorization 2 = k.factorization 2 := by
  have hk2 : k % 2 = 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hq0 : q ≠ 0 := by omega
  have hp : p % 2 = 1 := by
    have : (p + 1) % 2 = 0 := by rw [hpk, Nat.mul_mod, hk2]; norm_num
    omega
  have hqfac : q.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => by omega)
  rw [two_val_one_add_pow_of_odd hp he, hpk, Nat.factorization_mul hq0 hk0,
      Finsupp.add_apply, hqfac, zero_add]

lemma v2_global_balance {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1)
    (ha : padicValNat 2 n % 2 = 0) :
    n.primeFactors.card ≤ padicValNat 2 n + 1 ∧
    padicValNat 2 n + 1 = 2 + ∑ r ∈ n.primeFactors \ {2, 3},
      (1 + r ^ n.factorization r).factorization 2 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
  have h3pf : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by omega)
  have ha_pos : 1 ≤ padicValNat 2 n := by
    rw [← fact2_eq]
    exact fact_pos h2pf
  have h3e : 3 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h3pf⟩
  have hsdiff : n.primeFactors \ {2, 3} = (n.primeFactors.erase 2).erase 3 := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    tauto
  have hcount := congrArg (fun x : ℕ => x.factorization 2) (prod_eq_two_mul hn)
  have hprod_nz : ∀ r ∈ n.primeFactors, 1 + r ^ n.factorization r ≠ 0 := fun _ _ => by positivity
  rw [Nat.factorization_prod_apply hprod_nz,
      Nat.factorization_mul (by decide : 2 ≠ 0) hn0,
      Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_apply,
      if_pos rfl, add_comm 1, fact2_eq] at hcount
  rw [← Finset.add_sum_erase _ _ h2pf, ← Finset.add_sum_erase _ _ h3e, ← hsdiff] at hcount
  have hv2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [fact2_eq]
    intro h
    have hd2 : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    rw [add_comm] at h
    have : 2 ∣ 1 := (Nat.dvd_add_right hd2).mp h
    omega
  have hv3 : (1 + 3 ^ n.factorization 3).factorization 2 = 2 := by
    rw [h3]
    norm_num
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.prime_two.factorization_pow, Finsupp.single_apply, if_pos rfl]
  have heq : padicValNat 2 n + 1 =
      2 + ∑ r ∈ n.primeFactors \ {2, 3}, (1 + r ^ n.factorization r).factorization 2 := by
    rw [hv2, hv3] at hcount
    omega
  have hRge : (n.primeFactors \ {2, 3}).card ≤
      ∑ r ∈ n.primeFactors \ {2, 3}, (1 + r ^ n.factorization r).factorization 2 := by
    calc (n.primeFactors \ {2, 3}).card = ∑ _r ∈ n.primeFactors \ {2, 3}, 1 := by simp
      _ ≤ ∑ r ∈ n.primeFactors \ {2, 3}, (1 + r ^ n.factorization r).factorization 2 := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [hsdiff] at hr
          have hrpf : r ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
          have hr2 : r ≠ 2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
          have hrodd := (Nat.prime_of_mem_primeFactors hrpf).odd_of_ne_two hr2
          have h2d : 2 ∣ 1 + r ^ n.factorization r := by
            rw [add_comm]
            exact even_iff_two_dvd.mp (hrodd.pow.add_one)
          exact Nat.prime_two.factorization_pos_of_dvd (by positivity) h2d
  have hcard : n.primeFactors.card = (n.primeFactors \ {2, 3}).card + 2 := by
    have h2 := Finset.card_pos.mpr ⟨2, h2pf⟩
    have h1 := Finset.card_pos.mpr ⟨3, h3e⟩
    rw [Finset.card_erase_of_mem h2pf] at h1
    rw [hsdiff, Finset.card_erase_of_mem h3e, Finset.card_erase_of_mem h2pf]
    omega
  exact ⟨by omega, heq⟩

lemma case_k_mod_10 {n q p k : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hq2 : q % 2 = 1)
    (huniq : ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q)
    (hpm : p ∈ n.primeFactors)
    (hpe : n.factorization p % 2 = 1)
    (hp3 : p % 3 = 1)
    (hpk : p + 1 = q * k)
    (hk6 : k % 6 = 4)
    (hk4 : k % 4 = 2)
    (hqk : ¬ q ∣ k) :
    p % 12 = 1 ∧ (1 + p ^ n.factorization p).factorization 2 = 1 ∧
      ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ n.factorization r % 2 = 0 ∧ r ∣ k / 2 := by
  have hp4 : p % 4 = 1 := by
    have : (p + 1) % 4 = (q * k) % 4 := congrArg (· % 4) hpk
    rw [Nat.mul_mod, hk4] at this
    rcases (by omega : q % 4 = 1 ∨ q % 4 = 3) with h | h <;> rw [h] at this <;> omega
  have hp12 : p % 12 = 1 := by omega
  have hk2_eq : k.factorization 2 = 1 := by
    have hk0 : k ≠ 0 := by omega
    have h1 := Nat.prime_two.factorization_pos_of_dvd hk0 (by omega : 2 ∣ k)
    have hlt : ¬ 2 ≤ k.factorization 2 := by
      rw [← Nat.prime_two.pow_dvd_iff_le_factorization hk0]
      norm_num
      omega
    omega
  have hv2 : (1 + p ^ n.factorization p).factorization 2 = 1 := by
    rw [p_pow_v2_eq_k hq2 hpe hpk hk6, hk2_eq]
  have hm3 : (k / 2) % 3 = 2 := by omega
  obtain ⟨r, hrp, hrk, hr3⟩ := exists_prime_mod3 (k / 2) hm3
  have hr2 : r ≠ 2 := by
    rintro rfl
    have : 2 ∣ k / 2 := hrk
    omega
  have hrq : r ≠ q := by
    rintro rfl
    exact hqk (hrk.trans (Nat.div_dvd_of_dvd (by omega : 2 ∣ k)))
  have hr_add_p : r ∣ p + 1 := by
    rw [hpk]
    exact (hrk.trans (Nat.div_dvd_of_dvd (by omega : 2 ∣ k))).mul_left q
  have hodd_pow : p + 1 ∣ 1 + p ^ n.factorization p := by
    have h := Odd.nat_add_dvd_pow_add_pow p 1 (Nat.odd_iff.mpr hpe)
    rw [one_pow] at h
    simpa [add_comm] using h
  have hrn : r ∣ n := dvd_of_dvd_two_mul (cop2 hrp hr2)
    (dvd_two_mul_of_src hn hpm (hr_add_p.trans hodd_pow))
  have hrS : r ∈ S := mem_S_of hn hS huniq hrp hr2 hr3 hrq hrn
  have hrm : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrn, hn.2.ne'⟩
  have hre : n.factorization r % 2 = 0 := by
    by_contra h
    exact hrq (huniq r hrm hr3 (by omega))
  exact ⟨hp12, hv2, r, hrS, hrq, hr3, hre, hrk⟩

lemma odd_exp_of_dvd_three_mod_four {p t e : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hd : p ∣ 1 + t ^ e) : e % 2 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra h
  obtain ⟨j, rfl⟩ : ∃ j, e = 2 * j := ⟨e / 2, by omega⟩
  have hz : ((1 + t ^ (2 * j) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hsq : IsSquare (-1 : ZMod p) :=
    ⟨(t : ZMod p) ^ j, by rw [← sq, ← pow_mul, mul_comm j 2]; linear_combination -hz⟩
  exact ZMod.exists_sq_eq_neg_one_iff.mp hsq hp4

lemma symbol_of_supply {p t e : ℕ} [Fact p.Prime] (oe : Odd e) (dv : p ∣ 1 + t ^ e) :
    legendreSym p t = legendreSym p (-1) := by
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  have pow : (t : ZMod p) ^ e = -1 := by linear_combination z
  have nz : ((t : ℤ) : ZMod p) ≠ 0 := by
    push_cast
    intro h
    rw [h, zero_pow oe.pos.ne'] at pow
    simp at pow
  have eq := congrArg (quadraticChar (ZMod p)) pow
  rw [map_pow] at eq
  have eq' : (legendreSym p (t : ℤ)) ^ e = legendreSym p (-1) := by
    simpa only [legendreSym, Int.cast_natCast, Int.cast_neg, Int.cast_one] using eq
  rcases legendreSym.eq_one_or_neg_one p nz with h | h
  · simpa [h] using eq'
  · simpa [h, oe.neg_one_pow] using eq'

lemma no_return {p t e f : ℕ} (pp : p.Prime) (tp : t.Prime) (p4 : p % 4 = 3)
    (t2 : t ≠ 2) (oe : Odd e) (of' : Odd f) (dv : p ∣ 1 + t ^ f) : ¬ t ∣ 1 + p ^ e := by
  let : Fact p.Prime := ⟨pp⟩
  let : Fact t.Prime := ⟨tp⟩
  intro back
  have a := symbol_of_supply of' dv
  have b := symbol_of_supply oe back
  rw [legendreSym.at_neg_one (p := p) (by omega), ZMod.χ₄_nat_three_mod_four p4] at a
  rw [legendreSym.at_neg_one t2] at b
  have to' := Nat.odd_iff.mp (tp.odd_of_ne_two t2)
  by_cases t4 : t % 4 = 1
  · rw [ZMod.χ₄_nat_one_mod_four t4] at b
    have reciprocity := legendreSym.quadratic_reciprocity_one_mod_four (p := t) (q := p) t4 (by omega)
    omega
  · have tm : t % 4 = 3 := by omega
    rw [ZMod.χ₄_nat_three_mod_four tm] at b
    have reciprocity := legendreSym.quadratic_reciprocity_three_mod_four (p := p) (q := t) p4 tm
    omega

lemma case_four_dvd_k {n q p k : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1)
    (ha : padicValNat 2 n % 2 = 0)
    (hqm : q ∈ n.primeFactors)
    (hq1 : n.factorization q = 1)
    (hq2 : q % 2 = 1)
    (huniq : ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q)
    (hpm : p ∈ n.primeFactors)
    (hpe : n.factorization p % 2 = 1)
    (hp3 : p % 3 = 1)
    (hpq : p ≠ q)
    (hpk : p + 1 = q * k)
    (hk6 : k % 6 = 4)
    (hk4 : 4 ∣ k) :
    p % 12 = 7 ∧ n.primeFactors.card ≤ padicValNat 2 n ∧
      (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 3 ∧ r ≠ q ∧ r ≠ p ∧
        r % 3 = 1 ∧ n.factorization r % 2 = 1 ∧
        p ∣ 1 + r ^ n.factorization r ∧ ¬ r ∣ 1 + p ^ n.factorization p) := by
  have hk0mod4 : k % 4 = 0 := Nat.mod_eq_zero_of_dvd hk4
  have hp4 : p % 4 = 3 := by
    have : (p + 1) % 4 = (q * k) % 4 := congrArg (· % 4) hpk
    rw [Nat.mul_mod, hk0mod4] at this
    omega
  have hp12 : p % 12 = 7 := by omega
  have hbal := v2_global_balance hn h3 ha
  have hp2 : p ≠ 2 := by
    rintro rfl
    rw [fact2_eq] at hpe
    omega
  have hp3' : p ≠ 3 := by omega
  have hpsdiff : p ∈ n.primeFactors \ {2, 3} :=
    Finset.mem_sdiff.mpr ⟨hpm, by simp [hp2, hp3']⟩
  have hpval : 2 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    rw [p_pow_v2_eq_k hq2 hpe hpk hk6]
    rw [← Nat.prime_two.pow_dvd_iff_le_factorization (by omega)]
    norm_num
    exact hk4
  have hsum_ge : (n.primeFactors \ {2, 3}).card + 1 ≤
      ∑ r ∈ n.primeFactors \ {2, 3}, (1 + r ^ n.factorization r).factorization 2 := by
    rw [← Finset.add_sum_erase _ _ hpsdiff]
    have hrest : ((n.primeFactors \ {2, 3}).erase p).card ≤
        ∑ r ∈ (n.primeFactors \ {2, 3}).erase p, (1 + r ^ n.factorization r).factorization 2 := by
      calc ((n.primeFactors \ {2, 3}).erase p).card =
            ∑ _r ∈ (n.primeFactors \ {2, 3}).erase p, 1 := by simp
        _ ≤ _ := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr' := Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hr)
            have hr2 : r ≠ 2 := fun h => hr'.2 (by simp [h])
            have hrodd := (Nat.prime_of_mem_primeFactors hr'.1).odd_of_ne_two hr2
            have h2d : 2 ∣ 1 + r ^ n.factorization r := by
              rw [add_comm]
              exact even_iff_two_dvd.mp (hrodd.pow.add_one)
            exact Nat.prime_two.factorization_pos_of_dvd (by positivity) h2d
    have hc := Finset.card_erase_of_mem hpsdiff
    have hpos := Finset.card_pos.mpr ⟨p, hpsdiff⟩
    omega
  have hcard_sdiff : n.primeFactors.card = (n.primeFactors \ {2, 3}).card + 2 := by
    have hn0 := hn.2.ne'
    have h2pf : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
    have h3pf : 3 ∈ n.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (by omega)
    have h3e : 3 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h3pf⟩
    have hsdiff : n.primeFactors \ {2, 3} = (n.primeFactors.erase 2).erase 3 := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      tauto
    have h2 := Finset.card_pos.mpr ⟨2, h2pf⟩
    have h1 := Finset.card_pos.mpr ⟨3, h3e⟩
    rw [Finset.card_erase_of_mem h2pf] at h1
    rw [hsdiff, Finset.card_erase_of_mem h3e, Finset.card_erase_of_mem h2pf]
    omega
  have hcard_le : n.primeFactors.card ≤ padicValNat 2 n := by omega
  have hpp := Nat.prime_of_mem_primeFactors hpm
  have hpd : p ∣ 2 * n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hpm) 2
  rw [← prod_eq_two_mul hn] at hpd
  obtain ⟨r, hrm, hrd⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hpd
  have hrp := Nat.prime_of_mem_primeFactors hrm
  have hre : n.factorization r % 2 = 1 := odd_exp_of_dvd_three_mod_four hpp hp4 hrd
  have hr2 : r ≠ 2 := by
    rintro rfl
    rw [fact2_eq] at hre
    omega
  have hr3' : r ≠ 3 := by
    rintro rfl
    rw [h3, pow_one] at hrd
    have := Nat.le_of_dvd (by decide : 0 < 1 + 3) hrd
    omega
  have hqp_ge : 4 * q ≤ p + 1 := by
    have hk4' : 4 ≤ k := by omega
    have := Nat.mul_le_mul_left q hk4'
    omega
  have hrq : r ≠ q := by
    rintro rfl
    rw [hq1, pow_one] at hrd
    have hle := Nat.le_of_dvd (by omega : 0 < 1 + r) hrd
    have hq2le := hrp.two_le
    clear hpk
    omega
  have hrp_ne : r ≠ p := by
    rintro rfl
    have hpos := fact_pos hrm
    exact hrp.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self r (by omega))).mp hrd)
  have hr3 : r % 3 = 1 := by
    have h0 : r % 3 ≠ 0 := fun h =>
      hr3' ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hrp).mp (Nat.dvd_of_mod_eq_zero h)).symm
    have h2 : r % 3 ≠ 2 := fun h => hrq (huniq r hrm h hre)
    omega
  have hno := no_return hpp hrp hp4 hr2 (Nat.odd_iff.mpr hpe) (Nat.odd_iff.mpr hre) hrd
  exact ⟨hp12, hcard_le, r, hrm, hr2, hr3', hrq, hrp_ne, hr3, hre, hrd, hno⟩

lemma case_k_eq_4 {p q k e : ℕ} (hq2 : q % 2 = 1) (heo : e % 2 = 1)
    (hpk : p + 1 = q * k) (hk : k = 4) :
    (1 + p ^ e).factorization 2 = 2 ∧
    (q % 9 = 2 → p % 36 = 7) ∧
    (q % 9 = 5 → p % 36 = 19) := by
  subst hk
  have hv2 : (1 + p ^ e).factorization 2 = 2 := by
    rw [p_pow_v2_eq_k hq2 heo hpk (by norm_num)]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.prime_two.factorization_pow, Finsupp.single_apply, if_pos rfl]
  refine ⟨hv2, fun h2 => ?_, fun h5 => ?_⟩
  · obtain ⟨m, hm⟩ : ∃ m, q = 9 * m + 2 := ⟨q / 9, by omega⟩
    rw [hm] at hpk
    omega
  · obtain ⟨m, hm⟩ : ∃ m, q = 9 * m + 5 := ⟨q / 9, by omega⟩
    rw [hm] at hpk
    omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n;
  Erdos1052.IsUnitaryPerfect n →
  ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
  ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
  n.factorization 3 = 1 → a % 2 = 0 → 2 ≤ a →
  (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
    (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
    (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ a + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c - 1)) ∧
    (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ a + 1 → c ∈ S) ∧
    (a % 8 = 4 → 17 ∈ S) ∧ (a % 32 = 16 → 65537 ∈ S) ∧
    (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
    (a % 4 = 2 → 5 ∈ S ∧ q ≠ 5) ∧ (q = 5 → 4 ∣ a) ∧
    (a % 16 = 8 → 257 ∈ S) ∧ (a % 64 = 32 → 641 ∈ S) ∧
    (∃ c ∈ S, c % 3 = 2 ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c - 1 ∧
      (2 ^ a + 1).factorization c % 2 = 1 ∧
      ∃ r ∈ n.primeFactors, 3 < r ∧ r ≠ c ∧ (1 + r ^ n.factorization r).factorization c % 2 = 1) ∧
    a + 1 = 2 + ∑ r ∈ n.primeFactors \ {2, 3}, (1 + r ^ n.factorization r).factorization 2 ∧
    (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1 + p ^ n.factorization p ∧ n.factorization p % 2 = 1 ∧ p % 3 = 1 ∧
      ¬ q ∣ n.factorization p ∧
      (∀ r ∈ n.primeFactors, r ≠ p → ¬ q ∣ 1 + r ^ n.factorization r) ∧ ¬ q ∣ 2 ^ a + 1 ∧
      ∃ k, p + 1 = q * k ∧ k = 4 ∧ p % 12 = 7 ∧ (1 + p ^ n.factorization p).factorization 2 = 2 ∧
        (q % 9 = 2 → p % 36 = 7) ∧ (q % 9 = 5 → p % 36 = 19) ∧ n.primeFactors.card ≤ a ∧
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 3 ∧ r ≠ q ∧ r ≠ p ∧ r % 3 = 1 ∧
          n.factorization r % 2 = 1 ∧ p ∣ 1 + r ^ n.factorization r ∧ ¬ r ∣ 1 + p ^ n.factorization p)) →
  (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
  a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n;
  Erdos1052.IsUnitaryPerfect n →
  ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
  ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
  n.factorization 3 = 1 → a % 2 = 0 → 2 ≤ a →
  (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
    (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
    (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ a + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c - 1)) ∧
    (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ a + 1 → c ∈ S) ∧
    (a % 8 = 4 → 17 ∈ S) ∧ (a % 32 = 16 → 65537 ∈ S) ∧
    (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
    (a % 4 = 2 → 5 ∈ S ∧ q ≠ 5) ∧ (q = 5 → 4 ∣ a) ∧
    (a % 16 = 8 → 257 ∈ S) ∧ (a % 64 = 32 → 641 ∈ S) ∧
    (∃ c ∈ S, c % 3 = 2 ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c - 1 ∧
      (2 ^ a + 1).factorization c % 2 = 1 ∧
      ∃ r ∈ n.primeFactors, 3 < r ∧ r ≠ c ∧ (1 + r ^ n.factorization r).factorization c % 2 = 1) ∧
    a + 1 = 2 + ∑ r ∈ n.primeFactors \ {2, 3}, (1 + r ^ n.factorization r).factorization 2 ∧
    (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1 + p ^ n.factorization p ∧ n.factorization p % 2 = 1 ∧ p % 3 = 1 ∧
      ¬ q ∣ n.factorization p ∧
      (∀ r ∈ n.primeFactors, r ≠ p → ¬ q ∣ 1 + r ^ n.factorization r) ∧ ¬ q ∣ 2 ^ a + 1 ∧
      ∃ k, p + 1 = q * k ∧ 16 ≤ k ∧ k % 12 = 4 ∧ ¬ q ∣ k ∧ p % 12 = 7 ∧
        (1 + p ^ n.factorization p).factorization 2 = k.factorization 2 ∧ n.primeFactors.card ≤ a ∧
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 3 ∧ r ≠ q ∧ r ≠ p ∧ r % 3 = 1 ∧
          n.factorization r % 2 = 1 ∧ p ∣ 1 + r ^ n.factorization r ∧ ¬ r ∣ 1 + p ^ n.factorization p)) →
  (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
  a ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n;
  Erdos1052.IsUnitaryPerfect n →
  ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
  ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
  n.factorization 3 = 1 → a % 2 = 0 → 2 ≤ a →
  (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
    (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
    (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ a + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c - 1)) ∧
    (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ a + 1 → c ∈ S) ∧
    (a % 8 = 4 → 17 ∈ S) ∧ (a % 32 = 16 → 65537 ∈ S) ∧
    (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
    (a % 4 = 2 → 5 ∈ S ∧ q ≠ 5) ∧ (q = 5 → 4 ∣ a) ∧
    (a % 16 = 8 → 257 ∈ S) ∧ (a % 64 = 32 → 641 ∈ S) ∧
    (∃ c ∈ S, c % 3 = 2 ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c - 1 ∧
      (2 ^ a + 1).factorization c % 2 = 1 ∧
      ∃ r ∈ n.primeFactors, 3 < r ∧ r ≠ c ∧ (1 + r ^ n.factorization r).factorization c % 2 = 1) ∧
    a + 1 = 2 + ∑ r ∈ n.primeFactors \ {2, 3}, (1 + r ^ n.factorization r).factorization 2 ∧
    (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1 + p ^ n.factorization p ∧ n.factorization p % 2 = 1 ∧ p % 3 = 1 ∧
      ¬ q ∣ n.factorization p ∧
      (∀ r ∈ n.primeFactors, r ≠ p → ¬ q ∣ 1 + r ^ n.factorization r) ∧ ¬ q ∣ 2 ^ a + 1 ∧
      ∃ k, p + 1 = q * k ∧ 10 ≤ k ∧ k % 12 = 10 ∧ ¬ q ∣ k ∧ p % 12 = 1 ∧
        (1 + p ^ n.factorization p).factorization 2 = 1 ∧ n.primeFactors.card ≤ a + 1 ∧
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ n.factorization r % 2 = 0 ∧ r ∣ k / 2)) →
  (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
  a ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1.H1 := by
  classical
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn S hS hcard hbad h3 ha hw hrep
  obtain ⟨q, hqm, hq3, hq9, hq1, huniq, hc, hcs, h17, h65, hiff,
    p, hpm, hpq, hpd, hpe, hp3, hfree, k, hpk, hk6, hqk⟩ := hw
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha2 : 2 ≤ padicValNat 2 n := two_le_a hn ha
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hq2_ne : q ≠ 2 := by
    rintro rfl
    rw [fact2_eq] at hq1
    omega
  have hq2 : q % 2 = 1 := Nat.odd_iff.mp (hqp.odd_of_ne_two hq2_ne)
  obtain ⟨h5, hq5, h257, h641⟩ := fermat_forcing ha hq1 hS hcs hn0
  obtain ⟨hnq, huniq_q⟩ := unique_supplier_q hn ha hqm hq1 hpm hp3 hpd
  have hshared := shared_binary_prime hn hS h3 ha hq1 huniq hcs
  obtain ⟨hcard_le, hsum_bal⟩ := v2_global_balance hn h3 ha
  by_cases hk4mod : k % 4 = 0
  · have h4k : 4 ∣ k := Nat.dvd_of_mod_eq_zero hk4mod
    obtain ⟨hp12, hcard_le4, r, hrm, hr2, hr3', hrq, hrp, hr3, hre, hrd, hno⟩ :=
      case_four_dvd_k hn h3 ha hqm hq1 hq2 huniq hpm hpe hp3 hpq hpk hk6 h4k
    by_cases hk4 : k = 4
    · obtain ⟨hpv2, hq9_2, hq9_5⟩ := case_k_eq_4 hq2 hpe hpk hk4
      have hbound := hA1 n hn S hS hcard hbad h3 ha ha2
        ⟨q, hqm, hq3, hq9, hq1, huniq, hc, hcs, h17, h65, hiff,
         h5, hq5, h257, h641, hshared, hsum_bal,
         p, hpm, hpq, hpd, hpe, hp3, hfree, huniq_q, hnq,
         k, hpk, hk4, hp12, hpv2, hq9_2, hq9_5, hcard_le4,
         r, hrm, hr2, hr3', hrq, hrp, hr3, hre, hrd, hno⟩ hrep
      exact hbound.trans (le_max_left _ _)
    · have hk12 : k % 12 = 4 := by omega
      have hk16 : 16 ≤ k := by omega
      have hpv2 : (1 + p ^ n.factorization p).factorization 2 = k.factorization 2 :=
        p_pow_v2_eq_k hq2 hpe hpk hk6
      have hbound := hA2 n hn S hS hcard hbad h3 ha ha2
        ⟨q, hqm, hq3, hq9, hq1, huniq, hc, hcs, h17, h65, hiff,
         h5, hq5, h257, h641, hshared, hsum_bal,
         p, hpm, hpq, hpd, hpe, hp3, hfree, huniq_q, hnq,
         k, hpk, hk16, hk12, hqk, hp12, hpv2, hcard_le4,
         r, hrm, hr2, hr3', hrq, hrp, hr3, hre, hrd, hno⟩ hrep
      exact hbound.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hk4mod2 : k % 4 = 2 := by omega
    have hk12 : k % 12 = 10 := by omega
    have hk10 : 10 ≤ k := by omega
    obtain ⟨hp12, hpv2, r, hrS, hrq, hr3, hre, hrk⟩ :=
      case_k_mod_10 hn hS hq2 huniq hpm hpe hp3 hpk hk6 hk4mod2 hqk
    have hbound := hA3 n hn S hS hcard hbad h3 ha ha2
      ⟨q, hqm, hq3, hq9, hq1, huniq, hc, hcs, h17, h65, hiff,
       h5, hq5, h257, h641, hshared, hsum_bal,
       p, hpm, hpq, hpd, hpe, hp3, hfree, huniq_q, hnq,
       k, hpk, hk10, hk12, hqk, hp12, hpv2, hcard_le,
       r, hrS, hrq, hr3, hre, hrk⟩ hrep
    exact hbound.trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H1_R2
