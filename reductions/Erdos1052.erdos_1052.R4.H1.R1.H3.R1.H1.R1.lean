import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1

/-! For each counted source, minimize the exponent among divisors with odd
cofactor that retain a common prime. Removing an odd prime from this least
exponent, when possible, isolates a geometric quotient carrying the prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1

open scoped Classical

/-- Sources for which a simple prime already divides the factor at the
power-of-two part of the exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
    (n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧
      ∃ k t : ℕ, Odd t ∧ n.factorization q = 2 ^ k * t ∧
        1 < Nat.gcd s (1 + q ^ (2 ^ k)))).card ≤ A

/-- Sources where adjoining an odd prime to an exponent introduces a simple
prime through the corresponding geometric quotient, with the preceding
factor coprime to the simple part. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
    (n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧
      ∃ m r t : ℕ, r.Prime ∧ Odd r ∧ Odd t ∧ n.factorization q = m * r * t ∧
        Nat.Coprime s (1 + q ^ m) ∧
        1 < Nat.gcd s ((1 + q ^ (m * r)) / (1 + q ^ m)))).card ≤ B

lemma first_factor {s q e : ℕ} (he : 0 < e) (hg : 1 < Nat.gcd s (1 + q ^ e)) :
    (∃ k t : ℕ, Odd t ∧ e = 2 ^ k * t ∧ 1 < Nat.gcd s (1 + q ^ (2 ^ k))) ∨
    (∃ m r t : ℕ, r.Prime ∧ Odd r ∧ Odd t ∧ e = m * r * t ∧
      Nat.Coprime s (1 + q ^ m) ∧
      1 < Nat.gcd s ((1 + q ^ (m * r)) / (1 + q ^ m))) := by
  let P := fun d : ℕ => (∃ t : ℕ, Odd t ∧ e = d * t) ∧ 1 < Nat.gcd s (1 + q ^ d)
  have hex : ∃ d, P d := ⟨e, ⟨1, by decide, by simp⟩, hg⟩
  let d := Nat.find hex
  obtain ⟨⟨t, ht, het⟩, hd⟩ := Nat.find_spec hex
  change e = d * t at het
  change 1 < Nat.gcd s (1 + q ^ d) at hd
  rcases d.eq_two_pow_or_exists_odd_prime_and_dvd with ⟨k, hk⟩ | ⟨r, hr, hrdiv, hro⟩
  · exact Or.inl ⟨k, t, ht, hk ▸ het, hk ▸ hd⟩
  obtain ⟨m, hm⟩ := hrdiv
  have heq : d = m * r := hm.trans (Nat.mul_comm r m)
  have hmp : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    simp [heq, this] at het
    omega
  have hlt : m < d := by rw [heq]; simpa using Nat.mul_lt_mul_of_pos_left hr.one_lt hmp
  have hcop : Nat.Coprime s (1 + q ^ m) := by
    have hnot := Nat.find_min hex (show m < Nat.find hex from hlt)
    have hpos := Nat.gcd_pos_of_pos_right s (show 0 < 1 + q ^ m by omega)
    change Nat.gcd s (1 + q ^ m) = 1
    by_contra hne
    apply hnot
    exact ⟨⟨r * t, hro.mul ht, by rw [het, heq, Nat.mul_assoc]⟩, by omega⟩
  have hdiv : 1 + q ^ m ∣ 1 + q ^ (m * r) := by
    simpa [pow_mul] using hro.nat_add_dvd_pow_add_pow (x := 1) (y := q ^ m)
  have hfac := Nat.div_mul_cancel hdiv
  rw [heq, ← hfac, Nat.Coprime.gcd_mul_right_cancel_right _ hcop.symm] at hd
  exact Or.inr ⟨m, r, t, hr, hro, ht, heq ▸ het, hcop, hd⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, fun n hn => ?_⟩
  have ha := hA n hn
  have hb := hB n hn
  dsimp only at ha hb ⊢
  apply le_trans _ (Nat.add_le_add ha hb)
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hq, htwo, he, hg⟩ := Finset.mem_filter.mp hq
  rcases first_factor (by omega : 0 < n.factorization q) hg with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, htwo, he, h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, htwo, he, h⟩)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1
