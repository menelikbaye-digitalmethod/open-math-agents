import Mathlib
/-! # Concentration of Reduced words
Source: https://mathoverflow.net/questions/270758

Counterexample to any positive general lower bound: in every cyclic group of
order n ≥ 4, the symmetric generating set {1,-1} has degree two, and no set of
size at most n/2 contains the nonempty prefixes of even one reduced word of
length n-1. For even n this is exactly the proposed size n/d.
-/
namespace OMA.S_mo_270758

theorem main : ∀ (n : ℕ) (hn : 4 ≤ n),
    letI : NeZero n := ⟨by omega⟩
    let S : Finset (ZMod n) := {1, -1}
    S.card = 2 ∧
    (∀ s ∈ S, -s ∈ S) ∧
    AddSubgroup.closure (S : Set (ZMod n)) = ⊤ ∧
    ∀ B : Finset (ZMod n), B.card ≤ n / 2 →
    ¬ ∃ w : ℕ → ZMod n,
      (∀ i, i < n - 1 → w i ∈ S) ∧
      (∀ i, i + 1 < n - 1 → w (i + 1) ≠ -w i) ∧
      (∀ j, j < n - 1 → ∑ i ∈ Finset.range (j + 1), w i ∈ B) := by sorry
end OMA.S_mo_270758
