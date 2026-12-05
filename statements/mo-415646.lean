import Mathlib

/-!
# A large family of sets with big differences

Source: https://mathoverflow.net/questions/415646
Credit: @petepp2

Let `λ ≤ κ` be cardinals and `|Γ| = κ`. Is there a family `𝒜` of subsets of `Γ` of size `λ` with
`|𝒜| = κ^λ` such that `|A₀ \ (A₁ ∪ ⋯ ∪ Aₙ)| = λ` for all distinct `A₀, …, Aₙ ∈ 𝒜`? The poser knows
the answer is positive when `κ^λ = κ`, when `λ` is the least cardinal with `κ < κ^λ`, and when
`λ = κ`, and asks whether it is positive for all cardinals `λ ≤ κ`.

We state the positive answer for infinite `λ` (for finite `κ` and `λ ≥ 1` there are fewer than
`κ^λ` subsets of size `λ`, and for finite `λ` and infinite `κ` the partition construction works, so
infinite `λ` is the substantive case). Only `A₀` must differ from `A₁, …, Aₙ`; repetitions among
`A₁, …, Aₙ` do not change the union.
-/

namespace OMA.S_mo_415646

open Cardinal

/-- MathOverflow 415646: for infinite `λ ≤ |Γ|` there is a family of `|Γ|^λ` subsets of `Γ` of size
`λ` such that each member minus the union of finitely many other members still has size `λ`. -/
theorem main : ∀ (Γ : Type) (lam : Cardinal.{0}), ℵ₀ ≤ lam → lam ≤ #Γ →
    ∃ 𝒜 : Set (Set Γ), (∀ A ∈ 𝒜, #A = lam) ∧ #𝒜 = #Γ ^ lam ∧
      ∀ A₀ ∈ 𝒜, ∀ F : Finset (Set Γ), (↑F : Set (Set Γ)) ⊆ 𝒜 → A₀ ∉ F →
        #(↥(A₀ \ ⋃ A ∈ F, A)) = lam := by
  sorry

end OMA.S_mo_415646
