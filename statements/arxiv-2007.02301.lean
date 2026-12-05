import Mathlib

open scoped BigOperators Topology

namespace OMA.S_arxiv_2007_02301

universe u

open Classical in
abbrev Layer (F : Type u) [Field F] (k : ℕ) :=
  {f : Polynomial F // f.Monic ∧ (UniqueFactorizationMonoid.normalizedFactors f).card = k}

/-- The Erdős weight in the polynomial ring over a finite field. -/
noncomputable def weight (F : Type u) [Field F] [Fintype F] (f : Polynomial F) : ℝ :=
  1 / ((f.natDegree : ℝ) * (Fintype.card F : ℝ) ^ f.natDegree)

/-- Conjecture 6.2 of https://arxiv.org/html/2007.02301. -/
theorem main :
    ∀ (F : Type u) [Field F] [Fintype F], 5 ≤ Fintype.card F →
      (∀ k : ℕ, 0 < k → Summable (fun f : Layer F k => weight F f.val)) ∧
      ∀ k : ℕ, 0 < k →
        (∑' f : Layer F (k + 1), weight F f.val) < (∑' f : Layer F k, weight F f.val) := by
  sorry

end OMA.S_arxiv_2007_02301
