import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1

/-! Group the primes by the least prime divisor of their odd cofactor. -/

-- Reduction Erdos1052.erdos_1052.R4.H2.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R4.H2.R1.H2.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun q => q % 3 = 1 ∧
      3 ≤ n.factorization q ∧ Odd (n.factorization q))
    let f := fun q => Nat.minFac ((1 + q ^ n.factorization q) / (1 + q))
    (S.image f).card ≤ A

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun q => q % 3 = 1 ∧
      3 ≤ n.factorization q ∧ Odd (n.factorization q))
    let f := fun q => Nat.minFac ((1 + q ^ n.factorization q) / (1 + q))
    ∀ r ∈ S.image f, 2 ≤ n.factorization r → (S.filter (fun q => f q = r)).card ≤ B

/-- Each member of a fiber contributes a copy of the common odd prime to the balance product. -/
def H3 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p.Prime → p ≠ 2 →
    ∀ T : Finset ℕ, T ⊆ n.primeFactors →
    (∀ q ∈ T, p ∣ 1 + q ^ n.factorization q) → T.card ≤ n.factorization p

lemma quotient_prime {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (he : 3 ≤ e) (ho : Odd e) :
    let p := ((1 + q ^ e) / (1 + q)).minFac
    p.Prime ∧ p ≠ 2 ∧ p ∣ 1 + q ^ e := by
  obtain ⟨t, ht, hprod⟩ := OMA.R_Erdos1052_erdos_1052_R4_H2_R1.one_add_pow_odd_eq_mul_odd
    (hq.odd_of_ne_two hq2) ho
  have hlt : q < q ^ e := by
    simpa using (Nat.pow_lt_pow_right hq.one_lt (show 1 < e by omega))
  have ht1 : t ≠ 1 := by
    rintro rfl
    simp at hprod
    omega
  have hdiv : (1 + q ^ e) / (1 + q) = t := by
    rw [hprod, Nat.mul_div_cancel_left _ (by omega)]
  dsimp only
  rw [hdiv]
  refine ⟨Nat.minFac_prime ht1, ?_, ?_⟩
  · intro h
    have hd := Nat.minFac_dvd t
    rw [h] at hd
    obtain ⟨k, hk⟩ := ht
    omega
  · rw [hprod]
    exact dvd_mul_of_dvd_right (Nat.minFac_dvd t) _

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ hv
  refine ⟨A * max 1 B, fun n hn _ => ?_⟩
  let S := n.primeFactors.filter (fun q => q % 3 = 1 ∧
    3 ≤ n.factorization q ∧ Odd (n.factorization q))
  let f := fun q => Nat.minFac ((1 + q ^ n.factorization q) / (1 + q))
  apply le_trans (b := S.card)
  · apply Finset.card_le_card
    intro q hq
    obtain ⟨hp, _, _, he, ho, hm, _⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hp, hm, he, ho⟩
  · have hprime (q : ℕ) (hq : q ∈ S) :
        (f q).Prime ∧ f q ≠ 2 ∧ f q ∣ 1 + q ^ n.factorization q := by
      obtain ⟨hp, hm, he, ho⟩ := Finset.mem_filter.mp hq
      exact quotient_prime (Nat.prime_of_mem_primeFactors hp) (by omega) he ho
    calc
      S.card = ∑ r ∈ S.image f, (S.filter (fun q => f q = r)).card :=
        Finset.card_eq_sum_card_image f S
      _ ≤ ∑ _r ∈ S.image f, max 1 B := by
        apply Finset.sum_le_sum
        intro r hr
        by_cases h : 2 ≤ n.factorization r
        · exact (hB n hn r hr h).trans (le_max_right _ _)
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨hp, hne, _⟩ := hprime a ha
        apply (hv n (f a) hn hp hne _ _ _).trans (le_trans (by omega : n.factorization (f a) ≤ 1) (le_max_left _ _))
        · exact (Finset.filter_subset _ S).trans (Finset.filter_subset _ _)
        · intro q hq
          obtain ⟨hm, heq⟩ := Finset.mem_filter.mp hq
          exact heq ▸ (hprime q hm).2.2
      _ = (S.image f).card * max 1 B := by simp
      _ ≤ A * max 1 B := Nat.mul_le_mul_right _ (hA n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1
