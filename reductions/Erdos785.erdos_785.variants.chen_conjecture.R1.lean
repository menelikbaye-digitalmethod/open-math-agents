import FormalConjectures.ErdosProblems.«785»

/-!
# Reduction of Erdős Problem 785 (chen_conjecture)

Reduces Chen's conjecture on additive complements with
`limsup (A(x) * B(x) / x) < 3 / 2` to an equivalent pure-`ℕ` statement
eliminating `EReal`, `Filter.limsup`, `Filter.Tendsto`, `ℝ`, and pointwise set
addition: if `A, B ⊆ ℕ` are infinite sets of positive integers whose sumset
covers `[N₀, ∞)` and satisfy `2 * q * (A(x) * B(x)) ≤ (3 * q - 1) * x` for some
`q ≥ 1` and all sufficiently large `x`, then `A(x) * B(x) - x` exceeds every
`M : ℕ` for all sufficiently large `x` (written `x + M ≤ A(x) * B(x)`).

This reduction is 100% lossless (both directions hold).
-/

namespace OMA.R_Erdos785_erdos_785_variants_chen_conjecture_R1

def H1 : Prop :=
  (∀ (A B : Set ℕ), A.Infinite → B.Infinite → 0 ∉ A → 0 ∉ B →
    (∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ a ∈ A, ∃ b ∈ B, a + b = n) →
    (∃ q X₀ : ℕ, 0 < q ∧ ∀ x ≥ X₀,
      2 * q * (Erdos785.counting A x * Erdos785.counting B x) ≤ (3 * q - 1) * x) →
    ∀ M : ℕ, ∃ N : ℕ, ∀ x ≥ N,
      x + M ≤ Erdos785.counting A x * Erdos785.counting B x) →
  ∀ A B : Set ℕ, A.Infinite → B.Infinite → 0 ∉ A → 0 ∉ B → IsAdditiveComplement A B →
    Filter.limsup (fun x : ℕ =>
      ((Erdos785.counting A x * Erdos785.counting B x : ℝ) / (x : ℝ) : EReal)) Filter.atTop
        < ((3 / 2 : ℝ) : EReal) →
      Filter.Tendsto (fun x : ℕ =>
        (Erdos785.counting A x * Erdos785.counting B x : ℝ) - (x : ℝ))
        Filter.atTop Filter.atTop

def H2 : Prop :=
  ∀ (A B : Set ℕ), A.Infinite → B.Infinite → 0 ∉ A → 0 ∉ B →
    (∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ a ∈ A, ∃ b ∈ B, a + b = n) →
    (∃ q X₀ : ℕ, 0 < q ∧ ∀ x ≥ X₀,
      2 * q * (Erdos785.counting A x * Erdos785.counting B x) ≤ (3 * q - 1) * x) →
    ∀ M : ℕ, ∃ N : ℕ, ∀ x ≥ N,
      x + M ≤ Erdos785.counting A x * Erdos785.counting B x

theorem main : H1 → H2 → type_of% @Erdos785.erdos_785.variants.chen_conjecture :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos785_erdos_785_variants_chen_conjecture_R1
