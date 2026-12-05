import OMAReductions.R_wpc_entropy_influence_conjecture_R1

-- Reduction wpc-entropy-influence-conjecture.R1.H2.R1 of step wpc-entropy-influence-conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Natural-Log Non-Extremal-Level Integer-Constant Reduction (`wpc-entropy-influence-conjecture`)

Simplifies `OMA.R_wpc_entropy_influence_conjecture_R1.H2` by:
1. Eliminating the extremal Fourier levels `S = ∅` and `S = univ` (each level is a singleton, so
   its conditional entropy contribution is identically `0`) and thereby discharging `n ≤ 1`.
2. Replacing base-2 logarithm `Real.logb 2` by natural logarithm `Real.log` and the real constant
   `C : ℝ` by a natural number `K : ℕ`.
-/

namespace OMA.R_wpc_entropy_influence_conjecture_R1_H2_R1

open OMA.S_wpc_entropy_influence_conjecture

def H1 : Prop :=
  (∃ K : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ f : (Fin n → Bool) → Bool,
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n),
      fourier f S ^ 2 *
        Real.log ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
          fourier f T ^ 2) / fourier f S ^ 2)
      ≤ (K : ℝ) * totalInfluence f) →
  (∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    ∑ S : Finset (Fin n), fourier f S ^ 2 *
      Real.logb 2 ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
        fourier f T ^ 2) / fourier f S ^ 2)
      ≤ C * totalInfluence f)

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ f : (Fin n → Bool) → Bool,
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n),
      fourier f S ^ 2 *
        Real.log ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
          fourier f T ^ 2) / fourier f S ^ 2)
      ≤ (K : ℝ) * totalInfluence f

theorem main : H1 → H2 → OMA.R_wpc_entropy_influence_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_wpc_entropy_influence_conjecture_R1_H2_R1
