import OMAReductions.R_oeis_a250405_R1
import Mathlib

/-!
# Upper bound `k ≤ 4294967295` for terms of OEIS A250405

We prove `OMA.R_oeis_a250405_R1.H2`: every `k` satisfying `T k` (i.e., `0 < k` and the multiset of
totients of divisors of `k` equals the multiset of proper divisors of `k + 1`) satisfies
`k ≤ 4294967295`.

Proof:
1. Since `properDivisors (k + 1)` has no duplicates and `φ(1) = φ(2) = 1`, `2 ∤ k`, so `k` is odd
   and `k + 1` is even.
2. Every divisor `d > 1` of odd `k` satisfies `d ≥ 3`, so `φ(d)` is even; thus `1` is the only
   odd proper divisor of `k + 1`. Since `2 ∣ k + 1`, `k + 1` has no odd prime factor, so
   `k + 1 = 2 ^ m` for some `m ≥ 1`.
3. Every divisor `d ∣ k` has `φ(d) ∣ 2 ^ m`. In particular, no odd prime square `p ^ 2` can divide
   `k` (else `p ∣ φ(p ^ 2) ∣ 2 ^ m`), so `k` is squarefree and `m = |properDivisors (2 ^ m)| =
   |divisors k| = 2 ^ t`, where `t = k.primeFactors.card`.
4. If `m > 32`, then `t ≥ 6`, so `64 ∣ m`, hence `641 ∣ (2 ^ 64 - 1) ∣ (2 ^ m - 1) = k`, which
   forces `5 ∣ 640 = φ(641) ∣ 2 ^ m`, contradiction. Therefore `m ≤ 32` and `k ≤ 2 ^ 32 - 1`.
-/

open OMA.S_oeis_a250405

namespace A250405H2Proof

private lemma card_properDivisors_two_pow (m : ℕ) :
    (Nat.properDivisors (2 ^ m)).card = m := by
  have hEq : Nat.properDivisors (2 ^ m) = (Finset.range m).image (fun j => 2 ^ j) := by
    ext d
    simp only [Nat.mem_properDivisors, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hdvd, hlt⟩
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 2)).1 hdvd
      refine ⟨j, ?_, rfl⟩
      by_contra hge
      have : j = m := by omega
      subst this
      exact lt_irrefl _ hlt
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Nat.pow_dvd_pow 2 (by omega), Nat.pow_lt_pow_right (by omega) hj⟩
  rw [hEq, Finset.card_image_of_injOn, Finset.card_range]
  intro i _ j _ heq
  exact Nat.pow_right_injective (by omega : 1 < 2) heq

private lemma two_pow_sub_one_dvd {a b : ℕ} (h : a ∣ b) : 2 ^ a - 1 ∣ 2 ^ b - 1 := by
  obtain ⟨r, rfl⟩ := h
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
    have h2 : 1 ≤ 2 ^ (a * r) := Nat.one_le_pow _ 2 (by omega)
    have hsplit : 2 ^ (a * (r + 1)) - 1 = (2 ^ (a * r) - 1) * 2 ^ a + (2 ^ a - 1) := by
      rw [Nat.mul_add, mul_one, pow_add]
      have hmul : (2 ^ (a * r) - 1) * 2 ^ a + 2 ^ a = 2 ^ (a * r) * 2 ^ a := by
        have : 2 ^ (a * r) = (2 ^ (a * r) - 1) + 1 := by omega
        conv_rhs => rw [this]
        ring
      omega
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl

private lemma card_divisors_of_squarefree {k : ℕ} (hk : 0 < k)
    (hsq : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ k) :
    (Nat.divisors k).card = 2 ^ k.primeFactors.card := by
  rw [Nat.card_divisors (by omega)]
  have hfac : ∀ p ∈ k.primeFactors, k.factorization p + 1 = 2 := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ k := Nat.dvd_of_mem_primeFactors hp
    have hge1 : 1 ≤ k.factorization p := by
      have hpos := hprime.factorization_pos_of_dvd (by omega) hdvd
      omega
    have hlt2 : k.factorization p < 2 := by
      by_contra hge2
      have hdvd2 : p ^ 2 ∣ k :=
        dvd_trans (Nat.pow_dvd_pow p (by omega)) (Nat.ordProj_dvd k p)
      exact hsq p hprime hdvd2
    omega
  calc ∏ p ∈ k.primeFactors, (k.factorization p + 1)
      = ∏ _p ∈ k.primeFactors, 2 := Finset.prod_congr rfl hfac
    _ = 2 ^ k.primeFactors.card := by simp

end A250405H2Proof

theorem OMA.solution : OMA.R_oeis_a250405_R1.H2 := by
  intro k hk
  rcases hk with ⟨hkpos, hmul⟩
  have hodd : ¬ 2 ∣ k := by
    intro h2
    have hnd : ((Nat.properDivisors (k + 1)).val).Nodup := (Nat.properDivisors (k + 1)).nodup
    rw [← hmul] at hnd
    have h1mem : (1 : ℕ) ∈ Nat.divisors k := Nat.mem_divisors.2 ⟨one_dvd k, by omega⟩
    have h2mem : (2 : ℕ) ∈ Nat.divisors k := Nat.mem_divisors.2 ⟨h2, by omega⟩
    have hne : (1 : ℕ) ≠ 2 := by omega
    have hpair : ({1, 2} : Finset ℕ) ⊆ Nat.divisors k := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsub : ({1, 2} : Finset ℕ).val ≤ (Nat.divisors k).val := Finset.val_le_iff.2 hpair
    have hmap := Multiset.map_le_map (f := Nat.totient) hsub
    have hnd_sub := Multiset.nodup_of_le hmap hnd
    have h12 : ({1, 2} : Finset ℕ).val = (1 : ℕ) ::ₘ (2 : ℕ) ::ₘ 0 := by
      rw [Finset.insert_val_of_notMem (by simp), Finset.singleton_val]
      rfl
    have ht2 : Nat.totient 2 = 1 := by rw [Nat.totient_prime Nat.prime_two]
    rw [h12, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero,
      Nat.totient_one, ht2] at hnd_sub
    simp at hnd_sub
  have hno_odd_prime : ∀ q : ℕ, q.Prime → q ∣ k + 1 → q = 2 := by
    intro q hq hdvd
    by_contra hne2
    have hq_ge3 : 3 ≤ q := by
      have := hq.two_le
      omega
    have hq_odd : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with rfl | hoddq
      · contradiction
      · exact hoddq
    have h2dvd : 2 ∣ k + 1 := by omega
    have hq_lt : q < k + 1 := by
      have hle := Nat.le_of_dvd (by omega) hdvd
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact hlt
      · omega
    have hq_mem : q ∈ (Nat.properDivisors (k + 1)).val := by
      exact Nat.mem_properDivisors.2 ⟨hdvd, hq_lt⟩
    rw [← hmul, Multiset.mem_map] at hq_mem
    rcases hq_mem with ⟨d, hd, hphi⟩
    have hddvd : d ∣ k := (Nat.mem_divisors.1 hd).1
    have hd_ne2 : d ≠ 2 := fun h => by subst h; exact hodd hddvd
    have hd_ne1 : d ≠ 1 := fun h => by subst h; simp at hphi; omega
    have hd_ne0 : d ≠ 0 := fun h => by subst h; simp at hddvd; omega
    have hd_gt2 : 2 < d := by omega
    have heven : Even (Nat.totient d) := Nat.totient_even hd_gt2
    rw [hphi] at heven
    rcases heven with ⟨t, ht⟩
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k + 1 = 2 ^ m := by
    refine ⟨(k + 1).factorization 2, ?_⟩
    have hsupp : (k + 1).primeFactors ⊆ {2} := by
      intro q hq
      simp only [Finset.mem_singleton]
      exact hno_odd_prime q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
    have hprod := Nat.prod_factorization_pow_eq_self (show k + 1 ≠ 0 by omega)
    have hsub_eq : (∏ p ∈ (k + 1).primeFactors, p ^ (k + 1).factorization p) =
        2 ^ (k + 1).factorization 2 := by
      by_cases h2in : (2 : ℕ) ∈ (k + 1).primeFactors
      · have hpf : (k + 1).primeFactors = {2} := by
          ext q
          simp only [Finset.mem_singleton]
          exact ⟨fun h => Finset.mem_singleton.1 (hsupp h), fun h => h ▸ h2in⟩
        rw [hpf, Finset.prod_singleton]
      · exfalso
        have h2dvd : 2 ∣ k + 1 := by omega
        exact h2in (Nat.mem_primeFactors.2 ⟨by norm_num, h2dvd, by omega⟩)
    exact hprod.symm.trans hsub_eq
  have hphi_dvd : ∀ d : ℕ, d ∣ k → Nat.totient d ∣ 2 ^ m := by
    intro d hd
    have hmem : Nat.totient d ∈ (Nat.divisors k).val.map Nat.totient :=
      Multiset.mem_map.2 ⟨d, Nat.mem_divisors.2 ⟨hd, by omega⟩, rfl⟩
    rw [hmul, hm] at hmem
    exact (Nat.mem_properDivisors.1 hmem).1
  have hsq : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ k := by
    intro p hp hp2
    have hp_ne2 : p ≠ 2 := fun h => by
      subst h
      exact hodd (dvd_trans (by norm_num : 2 ∣ 2 ^ 2) hp2)
    have hphi := hphi_dvd (p ^ 2) hp2
    rw [Nat.totient_prime_pow hp (by omega)] at hphi
    have hp_dvd : p ∣ 2 ^ m := dvd_trans (show p ∣ p ^ (2 - 1) * (p - 1) by simp) hphi
    have h2p : p ∣ 2 := hp.dvd_of_dvd_pow hp_dvd
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h2p
    exact hp_ne2 this
  have hcard : (Nat.divisors k).card = m := by
    have hsz := congrArg Multiset.card hmul
    rw [Multiset.card_map, hm] at hsz
    rw [Finset.card_def, hsz, ← Finset.card_def]
    exact A250405H2Proof.card_properDivisors_two_pow m
  have hm_pow : m = 2 ^ k.primeFactors.card := by
    rw [← hcard]
    exact A250405H2Proof.card_divisors_of_squarefree hkpos hsq
  have hm_le : m ≤ 32 := by
    by_contra hgt
    have ht_ge6 : 6 ≤ k.primeFactors.card := by
      by_contra hlt6
      have hle5 : k.primeFactors.card ≤ 5 := by omega
      have hpow_le : 2 ^ k.primeFactors.card ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) hle5
      omega
    have h64_dvd : 64 ∣ m := by
      rw [hm_pow]
      calc 64 = 2 ^ 6 := by norm_num
        _ ∣ 2 ^ k.primeFactors.card := Nat.pow_dvd_pow 2 ht_ge6
    have hk_eq : k = 2 ^ m - 1 := by omega
    have h641_dvd_64 : 641 ∣ 2 ^ 64 - 1 := by norm_num
    have h641_dvd_k : 641 ∣ k := by
      rw [hk_eq]
      exact dvd_trans h641_dvd_64 (A250405H2Proof.two_pow_sub_one_dvd h64_dvd)
    have hphi641 := hphi_dvd 641 h641_dvd_k
    have h641_prime : Nat.Prime 641 := by norm_num
    rw [Nat.totient_prime h641_prime] at hphi641
    have h5_dvd : 5 ∣ 2 ^ m := dvd_trans (by norm_num : 5 ∣ 641 - 1) hphi641
    have h5_dvd_2 : 5 ∣ 2 := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h5_dvd
    omega
  have hpow_le : 2 ^ m ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hm_le
  have h232 : 2 ^ 32 = 4294967296 := by norm_num
  omega
