import FormalConjectures.ErdosProblems.«456»

/-!
# Erdős Problem 456 (ii): an integer core for `p_n / m_n → ∞` on a density-one set

`p_n` is the least prime `≡ 1 (mod n)` and `m_n` the least `k > 0` with `n ∣ φ(k)`. The target
asks for a set `A` of density one along which `p_n / m_n → ∞`. `H2` is the integer core: such an
`A` along which, for every natural `M`, eventually `m_n > 0` and `M · m_n ≤ p_n`. `H1` is the
bridge: then `p_n / m_n ≥ M` eventually, and `M = ⌈b⌉₊` handles every real bound `b`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos456_erdos_456_parts_ii_R2

open Nat Filter
open scoped Topology Asymptotics Classical

/-- Bridge: `0 < m_n` and `M m_n ≤ p_n` eventually on `A` for every `M` gives `p_n/m_n → ∞` along `A`. -/
def H1 : Prop :=
  (∃ A : Set ℕ, Tendsto (fun N ↦ (count (· ∈ A) N : ℝ) / (N : ℝ)) atTop (𝓝 1) ∧
      ∀ M : ℕ, ∀ᶠ n in atTop ⊓ 𝓟 A, 0 < Erdos456.m n ∧ M * Erdos456.m n ≤ Erdos456.p n) →
    ∃ A : Set ℕ, Tendsto (fun N ↦ (count (· ∈ A) N : ℝ) / (N : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (Erdos456.p n : ℝ) / (Erdos456.m n : ℝ)) (atTop ⊓ 𝓟 A) atTop

/-- Integer core: a density-one `A` on which, for every `M`, eventually `0 < m_n` and `M m_n ≤ p_n`. -/
def H2 : Prop :=
  ∃ A : Set ℕ, Tendsto (fun N ↦ (count (· ∈ A) N : ℝ) / (N : ℝ)) atTop (𝓝 1) ∧
    ∀ M : ℕ, ∀ᶠ n in atTop ⊓ 𝓟 A, 0 < Erdos456.m n ∧ M * Erdos456.m n ≤ Erdos456.p n

theorem main : H1 → H2 → type_of% @Erdos456.erdos_456.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos456_erdos_456_parts_ii_R2
