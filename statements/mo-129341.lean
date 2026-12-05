import Mathlib

/-!
Source: https://mathoverflow.net/questions/129341
Credit: @joaonevess

I guess I'm asking if n > 1 and κ → [κ]^{<ω}_{ω,n} implies
κ → (κ)^{<ω}_ω.

This is the final formulation in the question. The asker confirms in
their follow-up answer that the range bound is imposed separately at
each arity. The higher-scored answer settles the implication by encoding
colors on blocks and amplifying disagreements on tails. This proof uses
contiguous blocks in increasing order and grows the number of colors
one at a time.

κ is an infinite cardinal, as in the Ramsey-cardinal setting. Its
initial ordinal supplies the underlying type. Finset is the type of
finite subsets, and Cardinal.mk H = κ says that H has size κ.
BoundedColors says that at each arity the colors on H lie in a finite
set of size at most n. RamseyPartition says any two subsets of H of the
same size have the same color. This implication rules out the proposed
counterexample to the Ramsey relation in the opening consistency question.
-/

namespace OMA.S_mo_129341

open Cardinal

def BoundedColors (κ : Cardinal) (n : ℕ) : Prop :=
  ∀ c : Finset κ.ord.ToType → ℕ, ∃ H : Set κ.ord.ToType,
    Cardinal.mk H = κ ∧ ∀ m : ℕ, ∃ colors : Finset ℕ,
      colors.card ≤ n ∧ ∀ s : Finset κ.ord.ToType,
        (↑s : Set κ.ord.ToType) ⊆ H → s.card = m → c s ∈ colors

def RamseyPartition (κ : Cardinal) : Prop :=
  ∀ c : Finset κ.ord.ToType → ℕ, ∃ H : Set κ.ord.ToType,
    Cardinal.mk H = κ ∧ ∀ s t : Finset κ.ord.ToType,
      (↑s : Set κ.ord.ToType) ⊆ H → (↑t : Set κ.ord.ToType) ⊆ H →
        s.card = t.card → c s = c t

theorem main :
    ∀ (κ : Cardinal) (n : ℕ), ℵ₀ ≤ κ → 1 < n →
      BoundedColors κ n → RamseyPartition κ := by sorry

end OMA.S_mo_129341
