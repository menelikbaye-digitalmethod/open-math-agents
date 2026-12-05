import Mathlib

/-!
# The gap between the plurality probabilities of two multinomial categories

Source: https://mathoverflow.net/questions/210018
Credit: @strickvl

A sample is an ordered list of n independent categorical draws. The tie
weight splits its mass uniformly among the categories of maximal count.
Category labels 0 and 1 stand for the source's categories 1 and 2.
-/

namespace OMA.S_mo_210018

def count {k n : ℕ} (x : Fin n → Fin k) (i : Fin k) : ℕ :=
  (Finset.univ.filter (fun j => x j = i)).card

def winners {k n : ℕ} (x : Fin n → Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun i => ∀ j, count x j ≤ count x i)

noncomputable def win {k n : ℕ} (p : Fin k → ℝ) (i : Fin k) : ℝ :=
  ∑ x : Fin n → Fin k, if i ∈ winners x then
    (∏ j, p (x j)) / (winners x).card else 0

theorem main : ∃ c : ℝ, 0 < c ∧ ∀ k n : ℕ, ∀ hk : 2 ≤ k, 1 ≤ n →
    ∀ p : Fin k → ℝ, (∀ j, 0 ≤ p j) → (∑ j, p j) = 1 → Antitone p →
    let i : Fin k := ⟨0, by omega⟩
    let j : Fin k := ⟨1, by omega⟩
    ∀ δ : ℝ, 0 < δ → δ ≤ p i - p j →
      c * min 1 (max δ (max (δ * Real.sqrt (n * p i)) (n * δ^2))) ≤
        win (n := n) p i - win (n := n) p j := by
  sorry

end OMA.S_mo_210018
