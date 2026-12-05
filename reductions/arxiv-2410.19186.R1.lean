import OMAStatements.S_arxiv_2410_19186

open Polynomial

namespace OMA.R_arxiv_2410_19186_R1

/-! Separate the explicit construction of primitives from their classification. -/

def H1 : Prop :=
  ∀ a b c : ℤ,
    let listed : Prop :=
      (a, b, c) ∈ ([(0, -2, 1), (1, 0, 0), (-2, 0, 0), (0, 1, -2),
        (1, -4, 0), (0, 2, 1), (-4, 1, 2), (2, 0, -4),
        (0, -5, 1), (1, 3, 0), (-5, 0, 3), (3, 1, -5)] : List (ℤ × ℤ × ℤ)) ∨
      ∃ m : ℕ,
        let t := (m : ℤ)
        (a, b, c) = (0, -2 * t - 2, 2 * t + 1) ∨
        (a, b, c) = (2 * t + 1, 0, 0) ∨
        (a, b, c) = (-2 * t - 2, 0, 0) ∨
        (a, b, c) = (0, 2 * t + 1, -2 * t - 2)
    let f : RatFunc ℂ :=
      let k : RatFunc ℂ := RatFunc.X
      (1 - k ^ (2 : ℕ)) ^ a * (1 + k - k ^ (2 : ℕ)) ^ b *
        (1 - 4 * k - k ^ (2 : ℕ)) ^ c / k ^ (a + b + c + 1)
    let primitive : Prop :=
      ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.derivative * Q - P * Q.derivative) =
          f * algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q ^ 2)
    listed → primitive

def H2 : Prop :=
  ∀ a b c : ℤ,
    let listed : Prop :=
      (a, b, c) ∈ ([(0, -2, 1), (1, 0, 0), (-2, 0, 0), (0, 1, -2),
        (1, -4, 0), (0, 2, 1), (-4, 1, 2), (2, 0, -4),
        (0, -5, 1), (1, 3, 0), (-5, 0, 3), (3, 1, -5)] : List (ℤ × ℤ × ℤ)) ∨
      ∃ m : ℕ,
        let t := (m : ℤ)
        (a, b, c) = (0, -2 * t - 2, 2 * t + 1) ∨
        (a, b, c) = (2 * t + 1, 0, 0) ∨
        (a, b, c) = (-2 * t - 2, 0, 0) ∨
        (a, b, c) = (0, 2 * t + 1, -2 * t - 2)
    let f : RatFunc ℂ :=
      let k : RatFunc ℂ := RatFunc.X
      (1 - k ^ (2 : ℕ)) ^ a * (1 + k - k ^ (2 : ℕ)) ^ b *
        (1 - 4 * k - k ^ (2 : ℕ)) ^ c / k ^ (a + b + c + 1)
    let primitive : Prop :=
      ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.derivative * Q - P * Q.derivative) =
          f * algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q ^ 2)
    primitive → listed

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2410_19186.main := by
  intro h₁ h₂ a b c
  exact ⟨h₂ a b c, h₁ a b c⟩

end OMA.R_arxiv_2410_19186_R1
