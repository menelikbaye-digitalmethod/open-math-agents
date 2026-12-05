import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R5

/-- Bound the repeated bases when the binary sum has the largest prime as
an oversized divisor. Only first-power divisibility is assumed here. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, (∀ r ∈ n.primeFactors, r ≤ q) →
      2 * padicValNat 2 n < q → q ∣ 1 + 2 ^ padicValNat 2 n →
      (n.primeFactors.filter fun p => 1 < n.factorization p).card ≤ K

/-- Bound the number of simple bases when no odd component supplies the
largest prime. The bound may depend on the number of repeated bases. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter fun p => 1 < n.factorization p).card ≤ K →
    ∀ q ∈ n.primeFactors, (∀ r ∈ n.primeFactors, r ≤ q) →
      (∀ p ∈ n.primeFactors.erase 2, ¬ q ∣ 1 + p ^ n.factorization p) →
      (n.primeFactors.filter fun p => ¬ 1 < n.factorization p).card ≤ L

lemma no_odd_source {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : 2 < q)
    (hd : q ^ n.factorization q ∣ 1 + 2 ^ padicValNat 2 n) :
    ∀ p ∈ n.primeFactors.erase 2, ¬ q ∣ 1 + p ^ n.factorization p := by
  intro p hp hbad
  have ht : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_of_one_le_padicValNat (one_le_padicValNat_two hn), hn.2.ne'⟩
  have bal := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ ht, Nat.factorization_def n Nat.prime_two] at bal
  have prodD := hbad.trans (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp)
  have excess := Nat.mul_dvd_mul hd prodD
  rw [bal, ← pow_succ] at excess
  have hc : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr (by omega)
  exact Nat.pow_succ_factorization_not_dvd hn.2.ne' hq
    ((hc.pow_left _).dvd_of_dvd_mul_left excess)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R1.H1 := by
  rintro ⟨K, hK⟩ h
  obtain ⟨L, hL⟩ := h K
  let S := ⋃ k ∈ Set.Iic (K + L), {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}
  have hs : S.Finite := (Set.finite_Iic _).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hs.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn ha q hq hmax hlarge hd
  have hpos : n.factorization q ≠ 0 := Finsupp.mem_support_iff.mp
    (by rwa [Nat.support_factorization] : q ∈ n.factorization.support)
  have hr := hK n hn q hq hmax hlarge ((dvd_pow_self q hpos).trans hd)
  have ht := one_le_padicValNat_two hn
  have hl := hL n hn hr q hq hmax (no_odd_source hn (Nat.prime_of_mem_primeFactors hq) (by omega) hd)
  have hc := Finset.card_filter_add_card_filter_not (s := n.primeFactors)
    (fun p => 1 < n.factorization p)
  have mem : n ∈ S := Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr
    ⟨(by change n.primeFactors.card ≤ K + L; omega), hn, rfl⟩⟩
  exact ha.not_ge (hA ⟨n, mem, rfl⟩)

end OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R1_H1_R1
