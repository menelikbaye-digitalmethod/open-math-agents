import OMAReductions.R_Green61_green_61_R1

-- Reduction Green61.green_61.R1.H1.R1 of step Green61.green_61.R1.H1
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Integer-Power Reduction of Ben Green's Open Problem 61 (`Green61`)

Eliminates `ℝ`, `ε > 0`, `Real.rpow`, and `∀ᶠ` from `OMA.R_Green61_green_61_R1.H1`, reducing
the sumset lower bound `n ^ (1 - ε) ≤ A.card` for sets `A` with `{1^2, ..., n^2} ⊆ A + A`
to the exact natural-number power inequality `n ^ (k - 1) ≤ A.card ^ k` for every integer `k ≥ 2`.
-/

namespace OMA.R_Green61_green_61_R1_H1_R1

open Filter Pointwise

def H1 : Prop :=
  (∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Finset ℕ),
    (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A → n ^ (k - 1) ≤ A.card ^ k) →
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℕ),
    (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A → ((n : ℝ) ^ (1 - ε)) ≤ A.card)

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Finset ℕ),
    (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A → n ^ (k - 1) ≤ A.card ^ k

theorem main : H1 → H2 → OMA.R_Green61_green_61_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_Green61_green_61_R1_H1_R1
