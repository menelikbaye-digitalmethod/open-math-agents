import OMAStatements.S_oeis_a097588

-- Credit: @RGerhardt-Pressmind
namespace OMA.R_oeis_a097588_R1

/-- Exact, pointwise arithmetic characterization of an eligible offset. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ q : ℕ, 1 < q → q < 8*p →
  ((primorial p - q).Prime ↔ (q.Prime ∧ p < q ∧ ∀ r : ℕ, r.Prime → p < r →
    r ^ 2 ≤ primorial p - q → ¬ r ∣ primorial p - q))

/-- The remaining existence problem concerns only prime offsets which
survive the displayed sieve. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p →
  ∃ q : ℕ, 1 < q ∧ q < 8*p ∧ (q.Prime ∧ p < q ∧ ∀ r : ℕ, r.Prime → p < r →
    r ^ 2 ≤ primorial p - q → ¬ r ∣ primorial p - q)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a097588.main := by
  intro sieve remaining n hn
  let p := Nat.nth Nat.Prime (n-1)
  change ∃ q : ℕ, 1 < q ∧ q < 8*p ∧ q < primorial p ∧ (primorial p - q).Prime
  have hp : p.Prime := Nat.prime_nth_prime _
  have h3 : 3 ≤ p := by
    simpa [p, Nat.nth_prime_one_eq_three] using
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (show 1 ≤ n-1 by omega)
  by_cases h7 : 7 ≤ p
  · obtain ⟨q,hq,hw,pass⟩ := remaining p hp h7
    have pr := (sieve p hp h7 q hq hw).mpr pass
    exact ⟨q,hq,hw,by have := pr.two_le; omega,pr⟩
  · have cases : p = 3 ∨ p = 5 := by
      interval_cases p <;> norm_num at *
    rcases cases with h | h
    · rw [h]; exact ⟨3, by decide, by decide, by decide, by decide⟩
    · rw [h]; exact ⟨7, by decide, by decide, by decide, by decide⟩

end OMA.R_oeis_a097588_R1
