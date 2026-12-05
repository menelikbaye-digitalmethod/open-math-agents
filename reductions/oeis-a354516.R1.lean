import OMAStatements.S_oeis_a354516

namespace OMA.R_oeis_a354516_R1
open OMA.S_oeis_a354516

/-- Count solutions using only the prime divisors of the gap; the zero gap has infinitely many. -/
def H1 : Prop := ∀ k : ℕ, numSol k = if k = 0 then ⊤ else
  {p : ℕ | p.Prime ∧ p ∣ k ∧ gpf (k + p) = p}.encard

/-- The first occurrences for the prime-divisor counts are increasing, squarefree,
and attain the full number of prime divisors. -/
def H2 : Prop :=
  (∀ n : ℕ, ∃ k : ℕ, 0 < k ∧ {p : ℕ | p.Prime ∧ p ∣ k ∧ gpf (k+p) = p}.encard = n) →
  let b := fun n : ℕ => sInf {k : ℕ | 0 < k ∧
    {p : ℕ | p.Prime ∧ p ∣ k ∧ gpf (k+p) = p}.encard = n}
  StrictMono b ∧ (∀ n : ℕ, Squarefree (b n)) ∧ (∀ n : ℕ, InA354525 (b n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354516.main := by
  intro h1 h2 hex
  have he (n k : ℕ) : numSol k = n ↔ 0 < k ∧
      {p : ℕ | p.Prime ∧ p ∣ k ∧ gpf (k+p) = p}.encard = n := by
    rw [h1 k]
    by_cases hk : k = 0
    · subst k; simp
    · simp [hk, Nat.pos_of_ne_zero hk]
  have eqA : a = (fun n : ℕ => sInf {k : ℕ | 0 < k ∧
      {p : ℕ | p.Prime ∧ p ∣ k ∧ gpf (k+p) = p}.encard = n}) := by
    funext n
    unfold a
    congr 1
    exact Set.ext (fun k => he n k)
  rw [eqA]
  exact h2 (fun n => by obtain ⟨k,hk⟩ := hex n; exact ⟨k,(he n k).mp hk⟩)

end OMA.R_oeis_a354516_R1
