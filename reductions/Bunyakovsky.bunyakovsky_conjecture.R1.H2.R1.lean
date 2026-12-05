import OMAReductions.R_Bunyakovsky_bunyakovsky_conjecture_R1

-- Reduction Bunyakovsky.bunyakovsky_conjecture.R1.H2.R1 of step Bunyakovsky.bunyakovsky_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Nonzero-Constant-Term, Residue-Normalized, and Positive-Prime Reduction of Bunyakovsky

For any polynomial `f : ℤ[X]` with `2 ≤ f.natDegree` satisfying `BunyakovskyCondition f`
and `SchinzelCondition {f}`, irreducibility forces `f.coeff 0 ≠ 0` (otherwise `X ∣ f` with
a non-unit quotient of degree `≥ 1`), each prime witness reduces modulo `p` into `[0, p)`
via `Polynomial.sub_dvd_eval_sub`, leading-term dominance yields a positivity threshold `M`,
and `Infinite` and `Int.natAbs` are eliminated in favor of positive prime values above any `N`.
-/

namespace OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R1

open Polynomial

def H1 : Prop :=
  (∀ f : ℤ[X], 2 ≤ f.natDegree → Irreducible f → 0 < f.leadingCoeff → f.coeff 0 ≠ 0 →
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ¬ (p : ℤ) ∣ f.eval (r : ℤ)) →
    (∃ M : ℕ, ∀ n : ℕ, M ≤ n → 0 < f.eval (n : ℤ)) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℕ, p.Prime ∧ f.eval (n : ℤ) = (p : ℤ)) →
  (∀ f : ℤ[X], 2 ≤ f.natDegree → BunyakovskyCondition f → SchinzelCondition {f} →
    Infinite {n : ℕ | (f.eval (n : ℤ)).natAbs.Prime})

def H2 : Prop :=
  ∀ f : ℤ[X], 2 ≤ f.natDegree → Irreducible f → 0 < f.leadingCoeff → f.coeff 0 ≠ 0 →
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ¬ (p : ℤ) ∣ f.eval (r : ℤ)) →
    (∃ M : ℕ, ∀ n : ℕ, M ≤ n → 0 < f.eval (n : ℤ)) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℕ, p.Prime ∧ f.eval (n : ℤ) = (p : ℤ)

theorem main : H1 → H2 → OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R1
