import OMAReductions.R_Superperfect_twoFivePerfect_R1_H1_R1

-- Reduction Superperfect.twoFivePerfect.R1.H1.R1.H2.R1 of step Superperfect.twoFivePerfect.R1.H1.R1.H2
-- Credit: @Oceanswave

/-!
# Division-Free Cyclotomic-5 Factorization for `(2, 5)`-Superperfect Numbers (`Superperfect`)

Eliminates `ZMod 5`, `5 ∣ e + 1`, and integer division `/ 5` from
`OMA.R_Superperfect_twoFivePerfect_R1_H1_R1.H2`: any prime `p` with `(p : ZMod 5) = 1` is odd and
satisfies `p = 10 * k + 1` (`1 ≤ k`), while `5 ∣ e + 1` gives `e = 5 * t + 4`. Grouping
`σ 1 (p ^ (5 * t + 4)) = ∑_{i < 5 * (t + 1)} p ^ i` in blocks of five extracts the exact
polynomial quotient `(1 + p + p ^ 2 + p ^ 3 + p ^ 4) / 5 = 2000 * k ^ 4 + 1000 * k ^ 3 +
200 * k ^ 2 + 20 * k + 1` with zero remainder.
-/

namespace OMA.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1

open ArithmeticFunction ArithmeticFunction.sigma

def H1 : Prop :=
  (∀ k t u : ℕ, 1 ≤ k → (10 * k + 1).Prime → (10 * k + 1).Coprime u → 1 < u →
    σ 1 (((2000 * k ^ 4 + 1000 * k ^ 3 + 200 * k ^ 2 + 20 * k + 1) *
      ∑ j ∈ Finset.range (t + 1), (10 * k + 1) ^ (5 * j)) * σ 1 u) ≠
      (10 * k + 1) ^ (5 * t + 4) * u) →
  (∀ p e u : ℕ, p.Prime → p.Coprime u → 1 < u →
    (p : ZMod 5) = 1 → 5 ∣ e + 1 → σ 1 ((σ 1 (p ^ e) / 5) * σ 1 u) ≠ p ^ e * u)

def H2 : Prop :=
  ∀ k t u : ℕ, 1 ≤ k → (10 * k + 1).Prime → (10 * k + 1).Coprime u → 1 < u →
    σ 1 (((2000 * k ^ 4 + 1000 * k ^ 3 + 200 * k ^ 2 + 20 * k + 1) *
      ∑ j ∈ Finset.range (t + 1), (10 * k + 1) ^ (5 * j)) * σ 1 u) ≠
      (10 * k + 1) ^ (5 * t + 4) * u

theorem main : H1 → H2 → OMA.R_Superperfect_twoFivePerfect_R1_H1_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1
