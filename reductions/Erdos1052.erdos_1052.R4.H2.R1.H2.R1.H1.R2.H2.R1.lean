import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R2

/-! Count sources by choosing a primitive divisor for each source and summing the fiber sizes. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R2_H2_R1

-- A matching uses each source and each primitive divisor at most once.
def H1 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 2 ≤ n.factorization 3 →
    ∀ (T : Finset ℕ) (g : ℕ → ℕ), Set.InjOn g T →
      (∀ r ∈ T,
        let q := g r
        r ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧
        q ≠ 2 ∧ q % 3 = 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
        r ∣ 1 + q ^ n.factorization q ∧
        ∀ k ∈ Finset.Ico 1 (2 * n.factorization q), ¬ r ∣ q ^ k - 1) → T.card ≤ M

-- Bound the number of sources incident to one primitive divisor.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 2 ≤ n.factorization 3 →
    ∀ r ∈ n.primeFactors, (n.primeFactors.filter (fun q =>
      q ≠ 2 ∧ q % 3 = 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      r ∣ 1 + q ^ n.factorization q ∧
      ∀ k ∈ Finset.Ico 1 (2 * n.factorization q), ¬ r ∣ q ^ k - 1)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R2.H2 := by
  classical
  rintro ⟨M, hM⟩ ⟨B, hB⟩
  refine ⟨M * B, fun n hn hthree => ?_⟩
  let S := n.primeFactors.filter (fun q =>
      q ≠ 2 ∧ q % 3 = 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      ∃ r ∈ n.primeFactors, r ∣ 1 + q ^ n.factorization q ∧
        ∀ k ∈ Finset.Ico 1 (2 * n.factorization q), ¬ r ∣ q ^ k - 1)
  change S.card ≤ M * B
  let E := fun q r : ℕ => r ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧
      q ≠ 2 ∧ q % 3 = 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      r ∣ 1 + q ^ n.factorization q ∧
      ∀ k ∈ Finset.Ico 1 (2 * n.factorization q), ¬ r ∣ q ^ k - 1
  have hex (q : ℕ) (hq : q ∈ S) : ∃ r, E q r := by
    obtain ⟨hp, hne, hmod, he, ho, r, hr, hd, hk⟩ := Finset.mem_filter.mp hq
    exact ⟨r, hr, hp, hne, hmod, he, ho, hd, hk⟩
  let f := fun q => if h : q ∈ S then (hex q h).choose else 0
  have hf (q) (hq : q ∈ S) : E q (f q) := by
    simpa [f, hq] using (hex q hq).choose_spec
  let T := S.image f
  have rep (r : ℕ) (hr : r ∈ T) : ∃ q ∈ S, f q = r := Finset.mem_image.mp hr
  let g := fun r => if h : r ∈ T then (rep r h).choose else 0
  have hg (r) (hr : r ∈ T) : g r ∈ S ∧ f (g r) = r := by
    simpa [g, hr] using (rep r hr).choose_spec
  have hedge (r) (hr : r ∈ T) : E (g r) r := by
    obtain ⟨hq, heq⟩ := hg r hr
    exact (congrArg (E (g r)) heq).mp (hf _ hq)
  have ht : T.card ≤ M := hM n hn hthree T g (by
    intro r hr s hs heq
    exact (hg r hr).2.symm.trans ((congrArg f heq).trans (hg s hs).2)) hedge
  calc
    S.card = ∑ r ∈ T, (S.filter (fun q => f q = r)).card :=
      Finset.card_eq_sum_card_image f S
    _ ≤ ∑ _r ∈ T, B := by
      apply Finset.sum_le_sum
      intro r hr
      apply le_trans _ (hB n hn hthree r (hedge r hr).1)
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hq
      have h : E q r := heq ▸ hf q hmem
      exact Finset.mem_filter.mpr h.2
    _ = T.card * B := by simp
    _ ≤ M * B := Nat.mul_le_mul_right B ht

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R2_H2_R1
