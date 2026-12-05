import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R3.H3.R1
-- Closes padicValNat 2 n ≤ 3 unconditionally via A ≥ 3 (which also forces 16 ∣ n, 2 ∈ n.primeFactors,
-- and 4 ≤ (n.primeFactors.erase 2).card whenever 4 ≤ padicValNat 2 n), and splits cleanly into
-- squarefree odd part (H1) vs non-squarefree odd part with an explicit repeated odd prime p^2 ∣ n (H2).

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3_H3_R1

open scoped Classical

private lemma even_part_facts {n : ℕ} (hpos : 0 < n) (h5 : 5 ≤ n.primeFactors.card)
    (h4 : 4 ≤ padicValNat 2 n) :
    16 ∣ n ∧ 2 ∈ n.primeFactors ∧ 4 ≤ (n.primeFactors.erase 2).card := by
  have hne : n ≠ 0 := by omega
  have h2p : Nat.Prime 2 := Nat.prime_two
  have hfac4 : 4 ≤ n.factorization 2 := by
    have : Fact (Nat.Prime 2) := ⟨h2p⟩
    rwa [Nat.factorization_def n h2p]
  have h16 : 16 ∣ n := by
    have h24 : 2 ^ 4 ∣ n := (h2p.pow_dvd_iff_le_factorization hne).mpr hfac4
    simpa using h24
  have h2dvd : 2 ∣ n := dvd_trans (by decide : 2 ∣ 16) h16
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h2p, h2dvd, hne⟩
  have herase : (n.primeFactors.erase 2).card = n.primeFactors.card - 1 :=
    Finset.card_erase_of_mem h2mem
  exact ⟨h16, h2mem, by omega⟩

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
  have hmne : m ≠ 0 := by
    intro h0
    have hpow := Nat.ordProj_dvd n 2
    rw [hfac] at hpow
    have heq : 2 ^ padicValNat 2 n * m = n := Nat.mul_div_cancel' hpow
    rw [h0, mul_zero] at heq
    exact hne heq.symm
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
    5 ≤ n.primeFactors.card → 4 ≤ padicValNat 2 n → 16 ∣ n →
    4 ≤ (n.primeFactors.erase 2).card →
    Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    5 ≤ n.primeFactors.card → 4 ≤ padicValNat 2 n → 16 ∣ n →
    4 ≤ (n.primeFactors.erase 2).card →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    (∃ p ∈ n.primeFactors.erase 2, p ^ 2 ∣ n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3.H3 := by
  intro h1 h2 _hcop _hcard
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max 3 (max A1 A2), ?_⟩
  intro n hUP h5
  by_cases h4 : 4 ≤ padicValNat 2 n
  · obtain ⟨h16, _, herase⟩ := even_part_facts hUP.2 h5 h4
    by_cases hsq : Squarefree (n / 2 ^ padicValNat 2 n)
    · exact le_trans (hA1 n hUP h5 h4 h16 herase hsq)
        (le_trans (le_max_left A1 A2) (le_max_right 3 _))
    · have hex := exists_sq_prime_of_not_squarefree_odd hUP.2 hsq
      exact le_trans (hA2 n hUP h5 h4 h16 herase hsq hex)
        (le_trans (le_max_right A1 A2) (le_max_right 3 _))
  · exact le_trans (by omega : padicValNat 2 n ≤ 3) (le_max_left 3 _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3_H3_R1
