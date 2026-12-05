import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3

/-! Disjoint blocks of a long chain force distinct primes congruent to two modulo three. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3_H2_R1

/-- Each counted prime contributes a factor of three to the unitary divisor sum. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤ A

/-- Bound a consecutive run in which no successor contributes a factor of three. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ (c : ℕ → ℕ) (k : ℕ),
      (∀ i ≤ k, c i ∈ n.primeFactors ∧ c i ≠ 2 ∧ n.factorization (c i) = 1 ∧ c i % 3 ≠ 2) →
      (∀ i < k, c i ∣ c (i + 1) + 1) → k ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  let w := B + 2
  refine ⟨(A + 1) * w, ?_⟩
  intro n hn S c k hm hd
  by_contra! hlong
  have inc : ∀ j ≤ k, ∀ i < j, c i < c j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj i hi
      obtain ⟨hp, hp2, _⟩ := Finset.mem_filter.mp (hm j (by omega))
      obtain ⟨hq, hq2, _⟩ := Finset.mem_filter.mp (hm (j+1) hj)
      have he := OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3.lt_of_edge
        (Nat.prime_of_mem_primeFactors hp) hp2 (Nat.prime_of_mem_primeFactors hq) hq2
        (hd j (by omega))
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hij | rfl
      · exact (ih (by omega) i hij).trans he
      · exact he
  have block (t : Fin (A + 1)) : ∃ i, t.val * w ≤ i ∧ i < (t.val + 1) * w ∧ c i % 3 = 2 := by
    have hend := Nat.mul_le_mul_right w t.isLt
    rw [Nat.succ_mul] at hend ⊢
    by_contra! hnone
    have h := hB n hn (fun j => c (t.val * w + j)) (B + 1) (by
      intro j hj
      have hx : t.val * w + j < t.val * w + w := by dsimp [w]; omega
      obtain ⟨hp, hp2, hpow⟩ := Finset.mem_filter.mp (hm (t.val * w + j) (by omega))
      exact ⟨hp, hp2, hpow, hnone _ (by omega) hx⟩) (by
      intro j hj
      apply hd
      have hjw : j < w := by dsimp [w]; omega
      omega)
    omega
  choose f hlo hhi hmod using block
  let mark := fun t : Fin (A+1) => c (f t)
  have bound (t : Fin (A+1)) : f t ≤ k := by
    exact ((hhi t).trans_le (Nat.mul_le_mul_right w t.isLt)).le.trans hlong.le
  have mono : StrictMono mark := by
    intro s t hst
    have hsep := Nat.mul_le_mul_right w (show s.val + 1 ≤ t.val from hst)
    exact inc _ (bound t) _ ((hhi s).trans_le (hsep.trans (hlo t)))
  have sub : Finset.univ.image mark ⊆ n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2) := by
    intro p hp
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hp, hp2, he⟩ := Finset.mem_filter.mp (hm _ (bound t))
    exact Finset.mem_filter.mpr ⟨hp, hp2, he, hmod t⟩
  have hc := (Finset.card_le_card sub).trans (hA n hn)
  simpa [Finset.card_image_of_injective _ mono.injective] using hc

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3_H2_R1
