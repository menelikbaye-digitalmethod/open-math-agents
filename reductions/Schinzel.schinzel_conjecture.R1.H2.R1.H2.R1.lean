import OMAReductions.R_Schinzel_schinzel_conjecture_R1_H2_R1

-- Reduction Schinzel.schinzel_conjecture.R1.H2.R1.H2.R1 of step Schinzel.schinzel_conjecture.R1.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Residue-Normalized and Positive-Prime Tail Reduction of Schinzel's Hypothesis H

Unpacks `BunyakovskyCondition` to `1 ≤ f.natDegree ∧ Irreducible f ∧ 0 < f.leadingCoeff`,
reduces each prime admissibility witness in `SchinzelCondition fs` modulo `p` into `[0, p)`
via `Polynomial.sub_dvd_eval_sub`, derives a uniform positivity threshold `M` from leading-term
dominance, and eliminates `Infinite` and `Int.natAbs` in favor of arbitrarily large `n ≥ N`
where every `f ∈ fs` takes a positive prime value.
-/

namespace OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1

open Polynomial

def H1 : Prop :=
  (∀ fs : Finset ℤ[X],
    (∀ f ∈ fs, 1 ≤ f.natDegree ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (r : ℤ)) →
    2 ≤ fs.card →
    (∃ M : ℕ, ∀ f ∈ fs, ∀ n : ℕ, M ≤ n → 0 < f.eval (n : ℤ)) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ f ∈ fs, ∃ p : ℕ, p.Prime ∧ f.eval (n : ℤ) = (p : ℤ)) →
  (∀ fs : Finset ℤ[X], (∀ f ∈ fs, BunyakovskyCondition f) → SchinzelCondition fs →
    2 ≤ fs.card →
    Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime})

def H2 : Prop :=
  ∀ fs : Finset ℤ[X],
    (∀ f ∈ fs, 1 ≤ f.natDegree ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (r : ℤ)) →
    2 ≤ fs.card →
    (∃ M : ℕ, ∀ f ∈ fs, ∀ n : ℕ, M ≤ n → 0 < f.eval (n : ℤ)) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ f ∈ fs, ∃ p : ℕ, p.Prime ∧ f.eval (n : ℤ) = (p : ℤ)

theorem main : H1 → H2 → OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1
