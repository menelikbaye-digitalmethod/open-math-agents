import FormalConjectures.ErdosProblems.«488»

namespace OMA.R_Erdos488_erdos_488_R1

/-- Passing from any finite `A ⊆ [2, ∞)` to its divisibility-minimal (primitive) subset
`A' = {a ∈ A | ∀ b ∈ A, b ∣ a → b = a}` preserves the set of multiples `B` identically while
not increasing `max A`, and cross-multiplying clears `ℚ` and `WithBot ℕ`, reducing Erdős
Problem 488 to pure-`ℕ` inequalities for primitive sets. -/
def H1 : Prop :=
  (∀ A : Finset ℕ, A.Nonempty → (∀ a ∈ A, 2 ≤ a) →
      (∀ a ∈ A, ∀ b ∈ A, a ∣ b → a = b) →
      ∀ n m : ℕ, n < m → (∀ a ∈ A, a ≤ n) →
        n * ((Finset.Icc 1 m).filter (fun k => ∃ a ∈ A, a ∣ k)).card <
          2 * m * ((Finset.Icc 1 n).filter (fun k => ∃ a ∈ A, a ∣ k)).card) →
  ∀ (A : Finset ℕ), A.Nonempty → 0 ∉ A → 1 ∉ A →
    letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
    ∀ᵉ (n : ℕ) (m > n), A.max ≤ n →
      ((Finset.Icc 1 m).filter (· ∈ B)).card / (m : ℚ) <
        2 * ((Finset.Icc 1 n).filter (· ∈ B)).card / n

/-- For every nonempty finite primitive set `A ⊆ [2, ∞)` and all `m > n ≥ max A`,
`n * |{k ∈ [1, m] | ∃ a ∈ A, a ∣ k}| < 2 * m * |{k ∈ [1, n] | ∃ a ∈ A, a ∣ k}|`. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A.Nonempty → (∀ a ∈ A, 2 ≤ a) →
    (∀ a ∈ A, ∀ b ∈ A, a ∣ b → a = b) →
    ∀ n m : ℕ, n < m → (∀ a ∈ A, a ≤ n) →
      n * ((Finset.Icc 1 m).filter (fun k => ∃ a ∈ A, a ∣ k)).card <
        2 * m * ((Finset.Icc 1 n).filter (fun k => ∃ a ∈ A, a ∣ k)).card

theorem main : H1 → H2 → type_of% @Erdos488.erdos_488 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos488_erdos_488_R1
