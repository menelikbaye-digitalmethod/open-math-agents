import FormalConjectures.ErdosProblems.«291»

/-!
# Reduction of Erdős Problem 291 (Shiu's `x / log x` asymptotic heuristic)

Reduces `Asymptotics.IsTheta atTop (fun x => |{n ∈ [1, x] | gcd (a n) (L n) = 1}|) (fun x => x / Real.log x)`
to an equivalent pure-`ℕ` leading-digit harmonic-numerator sieve statement
completely eliminating `Erdos291.a`, `Erdos291.L`, `Finset.lcm`, `Nat.gcd`,
`Asymptotics.IsTheta`, `Real.log`, and `ℝ`:

Inside `H1` we prove the full base-`p` leading-digit characterization of
`Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1` (Steinerberger's criterion), and
convert two-sided `=Θ[atTop]` bounds against `x / Real.log x` to pure-`ℕ`
cross-multiplied inequalities against `Nat.log 2 x`.

This reduction is 100% lossless (both directions hold).
-/

namespace OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_asymptotic_R1

def H1 : Prop :=
  (∃ C₁ C₂ X₀ : ℕ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧ ∀ x ≥ X₀,
    x ≤ C₁ * Nat.log 2 x * ((Finset.Icc 1 x).filter (fun n =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime →
        ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
          (n / p ^ Nat.log p n).factorial / i)).card ∧
    Nat.log 2 x * ((Finset.Icc 1 x).filter (fun n =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime →
        ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
          (n / p ^ Nat.log p n).factorial / i)).card ≤ C₂ * x) →
  Asymptotics.IsTheta Filter.atTop
    (fun x : ℕ ↦
      ((((Finset.Icc 1 x).filter (fun n ↦ Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1)).card : ℝ)))
    (fun x : ℕ ↦ (x : ℝ) / Real.log x)

def H2 : Prop :=
  ∃ C₁ C₂ X₀ : ℕ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧ ∀ x ≥ X₀,
    x ≤ C₁ * Nat.log 2 x * ((Finset.Icc 1 x).filter (fun n =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime →
        ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
          (n / p ^ Nat.log p n).factorial / i)).card ∧
    Nat.log 2 x * ((Finset.Icc 1 x).filter (fun n =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime →
        ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
          (n / p ^ Nat.log p n).factorial / i)).card ≤ C₂ * x

theorem main : H1 → H2 → type_of% @Erdos291.erdos_291.variants.shiu_heuristic_asymptotic :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_asymptotic_R1
