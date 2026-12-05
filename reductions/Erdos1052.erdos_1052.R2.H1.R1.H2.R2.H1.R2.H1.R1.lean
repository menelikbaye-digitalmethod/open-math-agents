import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2

/-!
For a simple prime factor p of a unitary perfect number, a repeated odd prime
in p + 1 can arise in two ways. Its square divides p + 1, or a second
prime-power component contributes the same prime. The valuation balance
characterizes the second case when the prime divides p + 1 only once.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H1_R1

/-- Bound the number of odd prime squares dividing one shifted simple prime. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    4 ≤ S.card → ∀ p ∈ S,
      ((p + 1).primeFactors.filter (fun q => q ≠ 2 ∧ q ^ 2 ∣ p + 1)).card ≤ A

/-- Bound the odd primes occurring once in the shift that another component also supplies. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    4 ≤ S.card → ∀ p ∈ S,
      ((p + 1).primeFactors.filter (fun q => q ≠ 2 ∧ ¬ q ^ 2 ∣ p + 1 ∧
        ∃ r ∈ n.primeFactors.erase p, q ∣ 1 + r ^ n.factorization r)).card ≤ B

/-- A prime occurring once in the shift is repeated in n precisely when another
prime-power component also supplies it. -/
theorem second_component_iff {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (he : n.factorization p = 1)
    (hq : q.Prime) (hodd : q ≠ 2) (hd : q ∣ p + 1) (hsq : ¬ q ^ 2 ∣ p + 1) :
    2 ≤ n.factorization q ↔ ∃ r ∈ n.primeFactors.erase p, q ∣ 1 + r ^ n.factorization r := by
  have ledger := OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2.private_valuation
    (T := {p}) hn (Finset.singleton_subset_iff.mpr hp)
    (by intro r hr; obtain rfl := Finset.mem_singleton.mp hr; exact he)
    (Finset.mem_singleton_self p) hodd (fun r hr _ => Finset.mem_singleton.mp hr)
  have one : 1 ≤ (p + 1).factorization q := (hq.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp hd
  have lt : ¬ 2 ≤ (p + 1).factorization q :=
    fun h => hsq ((hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr h)
  have single : (p + 1).factorization q = 1 := by omega
  rw [single, Finset.sdiff_singleton_eq_erase] at ledger
  rw [ledger]
  constructor
  · intro h
    have pos : 0 < ∑ r ∈ n.primeFactors.erase p, (1 + r ^ n.factorization r).factorization q := by
      omega
    obtain ⟨r, hr, hpos⟩ := Finset.sum_pos_iff.mp pos
    exact ⟨r, hr, (hq.dvd_iff_one_le_factorization (by positivity)).mpr hpos⟩
  · rintro ⟨r, hr, hdvd⟩
    have pos : 0 < ∑ s ∈ n.primeFactors.erase p, (1 + s ^ n.factorization s).factorization q :=
      Finset.sum_pos_iff.mpr ⟨r, hr, hq.factorization_pos_of_dvd (by positivity) hdvd⟩
    omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, ?_⟩
  intro n hn S R hfour p hp
  let squares := (p + 1).primeFactors.filter (fun q => q ≠ 2 ∧ q ^ 2 ∣ p + 1)
  let shared := (p + 1).primeFactors.filter (fun q => q ≠ 2 ∧ ¬ q ^ 2 ∣ p + 1 ∧
    ∃ r ∈ n.primeFactors.erase p, q ∣ 1 + r ^ n.factorization r)
  have cover : R.filter (fun q => q ∣ p + 1) ⊆ squares ∪ shared := by
    intro q hq
    obtain ⟨hqR, hd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqN, hodd, he⟩ := Finset.mem_filter.mp hqR
    have prime := Nat.prime_of_mem_primeFactors hqN
    have hqP := Nat.mem_primeFactors.mpr ⟨prime, hd, Nat.succ_ne_zero p⟩
    by_cases hs : q ^ 2 ∣ p + 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqP, hodd, hs⟩)
    · have pos := prime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hqN).2.2
          (Nat.dvd_of_mem_primeFactors hqN)
      obtain ⟨hpN, _, hpOne⟩ := Finset.mem_filter.mp hp
      have other := (second_component_iff hn hpN hpOne prime hodd hd hs).mp (by omega)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqP, hodd, hs, other⟩)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le squares shared).trans
    (Nat.add_le_add (hA n hn hfour p hp) (hB n hn hfour p hp)))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H1_R1
