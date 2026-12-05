import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1

/-! Separate the two contributions in the odd-prime lifting formula. -/
namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H2_R1

/-- For an odd prime dividing a plus component, lifting the exponent
splits its valuation into the Fermat-power valuation and the exponent valuation. -/
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → q.Prime → q ≠ 2 → 0 < e → q ∣ 1 + p ^ e →
    (1 + p ^ e).factorization q =
      (p ^ (q - 1) - 1).factorization q + e.factorization q

/-- Among the even-exponent components hit by the extremal prime, the
aggregate Fermat-power and exponent valuations eventually agree modulo two. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    q ∈ n.primeFactors → Odd (n.factorization q) → 2 * padicValNat 2 n < q →
    (∀ p ∈ n.primeFactors, Odd (n.factorization p) → p ≤ q) → q % 4 = 1 →
    let S := ((n.primeFactors.erase 2).filter (fun p => Even (n.factorization p))).filter
      (fun p => q ∣ 1 + p ^ n.factorization p)
    (∑ p ∈ S, (p ^ (q - 1) - 1).factorization q) % 2 =
      (∑ p ∈ S, (n.factorization p).factorization q) % 2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1.H2 := by
  rintro hl ⟨A, h⟩
  refine ⟨A, ?_⟩
  intro n q hn ha hq ho hb hm hmod
  let T := (n.primeFactors.erase 2).filter (fun p => Even (n.factorization p))
  let S := T.filter (fun p => q ∣ 1 + p ^ n.factorization p)
  have hpq := Nat.prime_of_mem_primeFactors hq
  have hne : q ≠ 2 := by omega
  have heq := h n q hn ha hq ho hb hm hmod
  change (∑ p ∈ S, (p ^ (q - 1) - 1).factorization q) % 2 =
    (∑ p ∈ S, (n.factorization p).factorization q) % 2 at heq
  change Even (∑ p ∈ T, (1 + p ^ n.factorization p).factorization q)
  have hs : (∑ p ∈ S, (1 + p ^ n.factorization p).factorization q) =
      ∑ p ∈ T, (1 + p ^ n.factorization p).factorization q := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hx
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun hd => hx (Finset.mem_filter.mpr ⟨hp, hd⟩)
  rw [← hs]
  have hv : ∀ p ∈ S, (1 + p ^ n.factorization p).factorization q =
      (p ^ (q - 1) - 1).factorization q + (n.factorization p).factorization q := by
    intro p hp
    obtain ⟨ht, hd⟩ := Finset.mem_filter.mp hp
    have hmem := (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).2
    apply hl p q _ (Nat.prime_of_mem_primeFactors hmem) hpq hne _ hd
    apply Nat.pos_of_ne_zero
    apply Finsupp.mem_support_iff.mp
    rwa [Nat.support_factorization]
  rw [Finset.sum_congr rfl hv, Finset.sum_add_distrib, Nat.even_iff]
  omega

end OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H2_R1
