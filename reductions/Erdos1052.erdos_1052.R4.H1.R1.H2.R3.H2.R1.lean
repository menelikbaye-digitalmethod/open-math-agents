import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H2_R1

/-- A bounded set of integer cuts meets every divisibility interval. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    ∃ T : Finset ℕ, T.card ≤ A ∧ ∀ p ∈ S, ∀ q ∈ S,
      p < q → p ∣ 1 + q → ∃ t ∈ T, p ≤ t ∧ t ≤ q

/-- Bound the support below a cut coming from shifted primes above it. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    ∀ t : ℕ, (S.filter (fun p => p ≤ t ∧ ∃ q ∈ S, t ≤ q ∧ p ∣ 1 + q)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, ?_⟩
  intro n hn S M hdis hM
  obtain ⟨T, hT, hcut⟩ := hA n hn
  let F := fun t : ℕ => S.filter (fun p => p ≤ t ∧ ∃ q ∈ S, t ≤ q ∧ p ∣ 1 + q)
  have assign (e : Finset ℕ) (he : e ∈ M) : ∃ p ∈ T.biUnion F, p ∈ e := by
    obtain ⟨p, hp, q, hq, hlt, hd, rfl⟩ := hM e he
    obtain ⟨t, ht, hpt, htq⟩ := hcut p hp q hq hlt hd
    exact ⟨p, Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr
      ⟨hp, hpt, q, hq, htq, hd⟩⟩, Finset.mem_insert_self _ _⟩
  choose f hf hmem using assign
  apply le_trans (Finset.card_le_card_of_injOn (fun e => if h : e ∈ M then f e h else 0) ?_ ?_)
    ((Finset.card_biUnion_le_card_mul T F B (fun t _ => hB n hn t)).trans
      (Nat.mul_le_mul_right B hT))
  · intro e he
    change e ∈ M at he
    simpa [he] using hf e he
  · intro e he g hg heq
    change e ∈ M at he
    change g ∈ M at hg
    simp only [dif_pos he, dif_pos hg] at heq
    by_contra hne
    exact (Finset.disjoint_left.mp (hdis he hg hne) (hmem e he)) (by change f e he ∈ g; rw [heq]; exact hmem g hg)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H2_R1
