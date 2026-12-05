import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1

def H1 : Prop :=
  ∃ P : Finset ℕ, ∀ n p c : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → p + 1 = 2 ^ c →
    ∀ r ∈ n.primeFactors, ∀ q : ℕ, q.Prime → q ≠ 2 →
      2 ≤ (1 + r ^ n.factorization r).factorization q → q ∈ P

def H2 : Prop :=
  ∃ P : Finset ℕ, ∀ n p c : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → p + 1 = 2 ^ c →
    ∀ r ∈ n.primeFactors, ∀ t ∈ n.primeFactors, r ≠ t →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + r ^ n.factorization r →
        q ∣ 1 + t ^ n.factorization t → q ∈ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R2.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A ∪ B, ?_⟩
  intro n p c hn hs hp hp2 hmin he hc q hq hne hv
  have hprime := Nat.prime_of_mem_primeFactors hq
  specialize hA n p c hn hs hp hp2 hmin he hc
  specialize hB n p c hn hs hp hp2 hmin he hc
  let v (r : ℕ) := (1 + r ^ n.factorization r).factorization q
  have bal := congrArg (fun k : ℕ => k.factorization q) (prod_eq_two_mul hn)
  simp only [Nat.factorization_prod_apply (fun (r : ℕ) (_ : r ∈ n.primeFactors) =>
      (by omega : 1 + r ^ n.factorization r ≠ 0)),
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_apply, Ne.symm hne, if_false, zero_add] at bal
  change ∑ r ∈ n.primeFactors, v r = n.factorization q at bal
  have dvd_of_pos {r : ℕ} (h : v r ≠ 0) : q ∣ 1 + r ^ n.factorization r := by
    by_contra hd
    exact h (Nat.factorization_eq_zero_of_not_dvd hd)
  by_cases hex : ∃ r ∈ n.primeFactors, v r ≠ 0
  · obtain ⟨r, hr, hvr⟩ := hex
    by_cases htwo : ∃ t ∈ n.primeFactors, t ≠ r ∧ v t ≠ 0
    · obtain ⟨t, ht, htr, hvt⟩ := htwo
      exact Finset.mem_union_right _ (hB t ht r hr htr q hprime hne
        (dvd_of_pos hvt) (dvd_of_pos hvr))
    · have hone : ∑ t ∈ n.primeFactors, v t = v r := by
        apply Finset.sum_eq_single r
        · intro t ht htr
          by_contra hvt
          exact htwo ⟨t, ht, htr, hvt⟩
        · exact fun h => (h hr).elim
      exact Finset.mem_union_left _ (hA r hr q hprime hne (by change 2 ≤ v r; omega))
  · have hz : ∑ r ∈ n.primeFactors, v r = 0 := Finset.sum_eq_zero fun r hr => by
          by_contra hvr
          exact hex ⟨r, hr, hvr⟩
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R2_H1_R1
