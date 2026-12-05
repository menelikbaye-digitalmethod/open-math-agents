import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3.R1
-- Uses the given Euler-product hypothesis and 7 ≤ n.primeFactors.card to prove unconditionally:
-- (1) 6 ≤ (n.primeFactors.erase 2).card;
-- (2) every odd prime factor contributes at least one factor of 2 to 2 * n, forcing
--     5 ≤ padicValNat 2 n and 32 ∣ n.
-- Splits cleanly into squarefree odd part (H1) vs non-squarefree odd part with an explicit
-- repeated odd prime witness p^2 ∣ n (H2).

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R1

open scoped Classical

private lemma five_le_v2_of_seven_primes {n : ℕ} (hpos : 0 < n) (h2dvd : 2 ∣ n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h7 : 7 ≤ n.primeFactors.card) :
    5 ≤ padicValNat 2 n ∧ 32 ∣ n ∧ 6 ≤ (n.primeFactors.erase 2).card := by
  have hne : n ≠ 0 := by omega
  have h2p : Nat.Prime 2 := Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨h2p⟩
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h2p, h2dvd, hne⟩
  have herase : (n.primeFactors.erase 2).card = n.primeFactors.card - 1 :=
    Finset.card_erase_of_mem h2mem
  have h6 : 6 ≤ (n.primeFactors.erase 2).card := by omega
  have hpow2_dvd : 2 ^ (n.primeFactors.erase 2).card ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨hpne2, hpmem⟩ := Finset.mem_erase.mp hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hpodd : Odd p := (hpprime.eq_two_or_odd).resolve_left hpne2 |> Nat.odd_iff.mpr
    have hpowodd : Odd (p ^ n.factorization p) := hpodd.pow
    obtain ⟨k, hk⟩ := hpowodd
    exact ⟨k + 1, by omega⟩
  have hsplit : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (1 + 2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
    (Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem).symm
  have h2_6_dvd_2n : 2 ^ 6 ∣ 2 * n := by
    rw [← hprod, hsplit]
    exact dvd_mul_of_dvd_right ((Nat.pow_dvd_pow 2 h6).trans hpow2_dvd) _
  have h32 : 32 ∣ n := by
    have h25 : 2 * 32 ∣ 2 * n := by simpa using h2_6_dvd_2n
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h25
  have hfac5 : 5 ≤ n.factorization 2 := by
    have h25 : 2 ^ 5 ∣ n := by simpa using h32
    exact (h2p.pow_dvd_iff_le_factorization hne).mp h25
  have hv5 : 5 ≤ padicValNat 2 n := by
    rwa [Nat.factorization_def n h2p] at hfac5
  exact ⟨hv5, h32, h6⟩

private lemma exists_sq_prime_of_not_squarefree_odd {n : ℕ} (hpos : 0 < n)
    (hnsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n)) :
    ∃ p ∈ n.primeFactors.erase 2, p ^ 2 ∣ n := by
  have hne : n ≠ 0 := by omega
  have h2p : Nat.Prime 2 := Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨h2p⟩
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n h2p
  set m := n / 2 ^ padicValNat 2 n
  have hmdvd : m ∣ n := Nat.div_dvd_of_dvd (by
    rw [← hfac]; exact Nat.ordProj_dvd n 2)
  have hnot2m : ¬ 2 ∣ m := by
    rw [show m = ordCompl[2] n by simp [m, hfac]]
    exact Nat.not_dvd_ordCompl h2p hne
  have hex : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ m := by
    by_contra hall
    push Not at hall
    apply hnsq
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    rw [← sq] at hpp
    exact hall p hp hpp
  obtain ⟨p, hp, hp2m⟩ := hex
  have hp2n : p ^ 2 ∣ n := hp2m.trans hmdvd
  have hpn : p ∣ n := dvd_trans (dvd_pow_self p (by decide)) hp2n
  have hpne2 : p ≠ 2 := by
    intro h2
    subst h2
    exact hnot2m (dvd_trans (dvd_pow_self 2 (by decide)) hp2m)
  exact ⟨p, Finset.mem_erase.mpr ⟨hpne2, Nat.mem_primeFactors.mpr ⟨hp, hpn, hne⟩⟩, hp2n⟩

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    7 ≤ n.primeFactors.card → 5 ≤ padicValNat 2 n → 32 ∣ n →
    6 ≤ (n.primeFactors.erase 2).card →
    Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    7 ≤ n.primeFactors.card → 5 ≤ padicValNat 2 n → 32 ∣ n →
    6 ≤ (n.primeFactors.erase 2).card →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    (∃ p ∈ n.primeFactors.erase 2, p ^ 2 ∣ n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1.H3 := by
  intro h1 h2 heuler _hodd2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max A1 A2, ?_⟩
  intro n hUP h7
  obtain ⟨hpos, h2dvd, hprod⟩ := heuler n hUP
  obtain ⟨hv5, h32, h6⟩ := five_le_v2_of_seven_primes hpos h2dvd hprod h7
  by_cases hsq : Squarefree (n / 2 ^ padicValNat 2 n)
  · exact le_trans (hA1 n hUP h7 hv5 h32 h6 hsq) (le_max_left A1 A2)
  · have hex := exists_sq_prime_of_not_squarefree_odd hpos hsq
    exact le_trans (hA2 n hUP h7 hv5 h32 h6 hsq hex) (le_max_right A1 A2)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R1
