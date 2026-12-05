import OMAReductions.R_oeis_a401368_R1

-- Reduction oeis-a401368.R1.H2.R1 of step oeis-a401368.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a401368_R1_H2_R1

open OMA.S_oeis_a401368

private def TwinIndex (k : ℕ) : Prop :=
  Nat.Prime (6 * k - 1) ∧ Nat.Prime (6 * k + 1)

private def CousinIndex (k : ℕ) : Prop :=
  Nat.Prime (6 * k + 1) ∧ Nat.Prime (6 * k + 5)

private def MixedIndexSum (k : ℕ) : Prop :=
  ∃ i j : ℕ, i + j = k ∧ 0 < i ∧ 0 < j ∧ TwinIndex i ∧ CousinIndex j

def H1 : Prop :=
  ∀ k : ℕ, 100 ≤ k →
    ((Nat.Prime (6 * k - 1) ∧ ¬ Nat.Prime (6 * k + 1)) ∨
      (¬ Nat.Prime (6 * k - 1) ∧ Nat.Prime (6 * k + 1))) →
    MixedIndexSum k

def H2 : Prop :=
  ∀ k : ℕ, 100 ≤ k → ¬ Nat.Prime (6 * k - 1) → ¬ Nat.Prime (6 * k + 1) →
    MixedIndexSum k

private theorem twinEndpoints {k : ℕ} (hk : 0 < k) (h : TwinIndex k) :
    IsTwinPrime (6 * k - 1) ∧ IsTwinPrime (6 * k + 1) := by
  rcases h with ⟨hlo, hhi⟩
  refine ⟨⟨hlo, Or.inr ?_⟩, ⟨hhi, Or.inl ?_⟩⟩
  · rwa [show 6 * k - 1 + 2 = 6 * k + 1 by omega]
  · rwa [show 6 * k + 1 - 2 = 6 * k - 1 by omega]

private theorem cousinEndpoints {k : ℕ} (h : CousinIndex k) :
    IsCousinPrime (6 * k + 1) ∧ IsCousinPrime (6 * k + 5) := by
  rcases h with ⟨hlo, hhi⟩
  refine ⟨⟨hlo, Or.inr ?_⟩, ⟨hhi, Or.inl ?_⟩⟩
  · rwa [show 6 * k + 1 + 4 = 6 * k + 5 by omega]
  · rwa [show 6 * k + 5 - 4 = 6 * k + 1 by omega]

theorem main : H1 → H2 → OMA.R_oeis_a401368_R1.H2 := by
  intro h1 h2 n hn _
  have cover (k : ℕ) (hk : 100 ≤ k) : TwinIndex k ∨ MixedIndexSum k := by
    by_cases hlo : Nat.Prime (6 * k - 1) <;> by_cases hhi : Nat.Prime (6 * k + 1)
    · exact Or.inl ⟨hlo, hhi⟩
    · exact Or.inr (h1 k hk (Or.inl ⟨hlo, hhi⟩))
    · exact Or.inr (h1 k hk (Or.inr ⟨hlo, hhi⟩))
    · exact Or.inr (h2 k hk hlo hhi)
  let k := n / 3
  have hk : 100 ≤ k := by
    dsimp [k]
    omega
  have hr : n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 := by
    dsimp [k]
    omega
  rcases cover k hk with ht | ⟨i, j, hij, hi, _, ht, hc⟩
  · have twins := twinEndpoints (show 0 < k by omega) ht
    have cousinThree : IsCousinPrime 3 := by norm_num [IsCousinPrime]
    rcases hr with hr | hr | hr
    · have hk' : 100 ≤ k - 1 := by omega
      rcases cover (k - 1) hk' with hp | ⟨i, j, hij, hi, _, ht', hc⟩
      · -- Los extremos interiores de los pares gemelos distan cuatro.
        have adjacentCousins : CousinIndex (k - 1) := by
          refine ⟨hp.2, ?_⟩
          rw [show 6 * (k - 1) + 5 = 6 * k - 1 by omega]
          exact ht.1
        exact ⟨5, 6 * (k - 1) + 1, by norm_num [IsTwinPrime],
          (cousinEndpoints adjacentCousins).1, by omega⟩
      · exact ⟨6 * i + 1, 6 * j + 5, (twinEndpoints hi ht').2,
          (cousinEndpoints hc).2, by omega⟩
    · exact ⟨6 * k - 1, 3, twins.1, cousinThree, by omega⟩
    · exact ⟨6 * k + 1, 3, twins.2, cousinThree, by omega⟩
  · have twins := twinEndpoints hi ht
    have cousins := cousinEndpoints hc
    rcases hr with hr | hr | hr
    · exact ⟨6 * i - 1, 6 * j + 1, twins.1, cousins.1, by omega⟩
    · exact ⟨6 * i + 1, 6 * j + 1, twins.2, cousins.1, by omega⟩
    · exact ⟨6 * i - 1, 6 * j + 5, twins.1, cousins.2, by omega⟩

end OMA.R_oeis_a401368_R1_H2_R1
