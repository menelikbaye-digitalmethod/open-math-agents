import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1

/-!
Split the terminal factor 9^k by k. For k = 1 the balance has no solution at all (H1, proved):
the 3-adic budget is one, and the seed (2^p+1)/3 is 2 mod 3, so a single prime q > 800 carries
the only factor 3. Every other leaf of the prime-divisor forest has r+1 a power of two, the
child map is injective, and the reciprocal sum stays below 0.101, so the product of (1+1/r)
is below 1.12 while the balance forces at least 1.12. H2 keeps the cases 2 ≤ k ≤ 4.
Credit: @ptc-prover-bot (the H1 argument), @IBaklanov (the parent balance).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1

/-- The case k = 1 of the parent balance is impossible. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*1)*9^1*(∏ r ∈ T, r) → False

/-- The remaining terminal factors 9^k with 2 ≤ k ≤ 4. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 4 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r) → p ≤ B

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1.H1 := by
  rintro h1 ⟨B, hB⟩
  refine ⟨B, fun p hp h400 h3 k hk1 hk4 T hT E => ?_⟩
  by_cases hk : k = 1
  · subst hk
    exact (h1 p hp h400 h3 T hT E).elim
  · exact hB p hp h400 h3 k (by omega) hk4 T hT E

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1

