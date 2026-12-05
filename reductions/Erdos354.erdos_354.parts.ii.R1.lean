import FormalConjectures.ErdosProblems.«354»

-- Credit: @Oceanswave

namespace OMA.R_Erdos354_erdos_354_parts_ii_R1

/-- Lossless decoupled pure-`ℕ` reduction of Erdős Problem #354(ii):
splits `FloorMultiples.interleave α β γ` into two independent finite index sets `S, T : Finset ℕ`
(even and odd indices), converts `Int.floor` to `Nat.floor` via positivity of `γ ^ i * α` and
`γ ^ j * β`, replaces `Irrational (α / β)` with integer-ratio incommensurability `q * α ≠ p * β`,
and eliminates `IsAddCompleteNatSeq'`, `subseqSums'`, `FloorMultiples`, `ℤ`, and `Filter.Eventually`. -/
def H1 : Prop :=
  (∃ γ : ℝ, 1 < γ ∧ γ < 2 ∧
      ∀ α β : ℝ, 0 < α → 0 < β →
        (∀ p q : ℕ, 1 ≤ q → (q : ℝ) * α ≠ (p : ℝ) * β) →
        ∃ K₀ : ℕ, ∀ k ≥ K₀, ∃ S T : Finset ℕ,
          k = (∑ i ∈ S, ⌊γ ^ i * α⌋₊) + (∑ j ∈ T, ⌊γ ^ j * β⌋₊)) →
  ∃ γ ∈ Set.Ioo (1 : ℝ) 2, ∀ᵉ (α > 0) (β > 0), Irrational (α / β) →
    IsAddCompleteNatSeq' (Erdos354.FloorMultiples.interleave α β γ)

/-- Decoupled `Nat.floor` subset-sum completeness for two incommensurable geometric progressions with base `γ ∈ (1, 2)`. -/
def H2 : Prop :=
  ∃ γ : ℝ, 1 < γ ∧ γ < 2 ∧
    ∀ α β : ℝ, 0 < α → 0 < β →
      (∀ p q : ℕ, 1 ≤ q → (q : ℝ) * α ≠ (p : ℝ) * β) →
      ∃ K₀ : ℕ, ∀ k ≥ K₀, ∃ S T : Finset ℕ,
        k = (∑ i ∈ S, ⌊γ ^ i * α⌋₊) + (∑ j ∈ T, ⌊γ ^ j * β⌋₊)

theorem main : H1 → H2 → type_of% @Erdos354.erdos_354.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos354_erdos_354_parts_ii_R1
