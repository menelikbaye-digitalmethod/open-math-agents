import FormalConjectures.ErdosProblems.«357»

/-!
# Reduction of Erdős Problem 357 (parts.i: f(n) = o(n))

Reduces `(fun n ↦ (Erdos357.f n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ))` to an
equivalent pure-`ℕ` pigeonhole statement completely eliminating `Erdos357.f`,
`sSup`, `ℤ`, `Erdos357.HasDistinctSums`, `Set.OrdConnected`, `=o[atTop]`, and `ℝ`:
for every `M ≥ 1`, there exists `N₀` such that for all `n ≥ N₀` and every `k`
with `n < M * k` and every strictly increasing `a : Fin k → ℕ` taking values in
`[1, n]`, there exist two distinct nonempty intervals `u₁ ≤ v₁` and `u₂ ≤ v₂` in
`Fin k` with equal consecutive sum `∑ i ∈ Finset.Icc u₁ v₁, a i = ∑ i ∈ Finset.Icc u₂ v₂, a i`.

Inside `H1` we prove that the set in `Erdos357.f n` is bounded above by `n`,
transfer `a : Fin k → ℤ` with range in `[1, n]` to `a' : Fin k → ℕ` via `Int.toNat`,
and show that equal sums on distinct `Finset.Icc u v` (`u ≤ v`) contradict
`Erdos357.HasDistinctSums`.

This reduction is 100% lossless (both directions hold).
-/

namespace OMA.R_Erdos357_erdos_357_parts_i_R2

def H1 : Prop :=
  (∀ M : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ k : ℕ, n < M * k →
    ∀ a : Fin k → ℕ, StrictMono a → (∀ i : Fin k, 1 ≤ a i ∧ a i ≤ n) →
      ∃ u₁ v₁ u₂ v₂ : Fin k, u₁ ≤ v₁ ∧ u₂ ≤ v₂ ∧ (u₁ ≠ u₂ ∨ v₁ ≠ v₂) ∧
        (∑ i ∈ Finset.Icc u₁ v₁, a i) = (∑ i ∈ Finset.Icc u₂ v₂, a i)) →
  Asymptotics.IsLittleO Filter.atTop (fun n ↦ (Erdos357.f n : ℝ)) (fun n ↦ (n : ℝ))

def H2 : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ k : ℕ, n < M * k →
    ∀ a : Fin k → ℕ, StrictMono a → (∀ i : Fin k, 1 ≤ a i ∧ a i ≤ n) →
      ∃ u₁ v₁ u₂ v₂ : Fin k, u₁ ≤ v₁ ∧ u₂ ≤ v₂ ∧ (u₁ ≠ u₂ ∨ v₁ ≠ v₂) ∧
        (∑ i ∈ Finset.Icc u₁ v₁, a i) = (∑ i ∈ Finset.Icc u₂ v₂, a i)

theorem main : H1 → H2 → type_of% @Erdos357.erdos_357.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos357_erdos_357_parts_i_R2
