import Mathlib

/-!
# Countable unions of null sets

The question discusses the measure-theoretic pigeonhole principle: a
countable union of null sets is null. In ordinary measure theory the
converse also holds, and neither direction requires the sets to be closed.
We formalize this fact for an arbitrary measure space. This does not address
its reverse-mathematical strength over RCA₀.

Source: https://mathoverflow.net/questions/444702
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_444702

open MeasureTheory

theorem main : ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) (S : ℕ → Set X),
    (∀ n, μ (S n) = 0) ↔ μ (⋃ n, S n) = 0 := by sorry

end OMA.S_mo_444702