import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H2_R1

/-- Choose an odd prime forced by the exact power of three, with bounded valuation. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 3 → n.factorization 3 ≤ B →
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ∣ 1 + 3 ^ n.factorization 3 ∧ n.factorization q ≤ D

/-- Count entries of a finite product divisible by a given prime using its valuation. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (f : ℕ → ℕ) (q : ℕ), q.Prime → (∀ p ∈ S, f p ≠ 0) →
    (S.filter (fun p => q ∣ f p)).card ≤ (∏ p ∈ S, f p).factorization q

/-- Bound the support that escapes both valuation counts. -/
def H3 : Prop :=
  ∀ B D : ℕ, ∃ L : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 3 → n.factorization 3 ≤ B →
    q.Prime → 2 < q → q ∣ 1 + 3 ^ n.factorization 3 → n.factorization q ≤ D →
    (n.primeFactors.filter (fun p => ¬ (p % 3 = 2 ∧ Odd (n.factorization p)) ∧
      ¬ q ∣ 1 + p ^ n.factorization p)).card ≤ L

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1.H2 := by
  intro hchoose hprod hrest B
  obtain ⟨D, hD⟩ := hchoose B
  obtain ⟨L, hL⟩ := hrest B D
  refine ⟨D + L, ?_⟩
  intro n hn hlo hhi
  obtain ⟨q, hq, hodd, hdiv, hval⟩ := hD n hn hlo hhi
  let S := n.primeFactors.filter (fun p => ¬ (p % 3 = 2 ∧ Odd (n.factorization p)))
  let P := fun p : ℕ => q ∣ 1 + p ^ n.factorization p
  have hcount := hprod n.primeFactors (fun p => 1 + p ^ n.factorization p) q hq
    (fun p _ => by omega)
  rw [OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1.balance_eq hn,
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega), zero_add] at hcount
  have hleft : (S.filter P).card ≤ (n.primeFactors.filter P).card :=
    Finset.card_le_card fun p hp => by
      obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, hd⟩
  have hright : (S.filter (fun p => ¬ P p)).card ≤ L := by
    simpa only [S, P, Finset.filter_filter] using hL n q hn hlo hhi hq hodd hdiv hval
  change S.card ≤ D + L
  rw [← Finset.card_filter_add_card_filter_not (s := S) (p := P)]
  exact Nat.add_le_add (hleft.trans (hcount.trans hval)) hright

end OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H2_R1
