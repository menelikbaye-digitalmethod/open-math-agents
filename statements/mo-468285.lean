import Mathlib

/-!
# Interchanging the infimum and limit of Hilbert-space functionals

Source: https://mathoverflow.net/questions/468285
-/

open Set Filter
open scoped Topology

namespace OMA.S_mo_468285

noncomputable def valuesInf {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : Set H) (a : H) : ℝ :=
  sInf ((fun q => inner ℝ a q) '' B)

/-- At each positive tolerance, it suffices that any finite subfamily
of a tail admit a common approximate minimizer at that tolerance. -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (B : Set H), B.Nonempty → Convex ℝ B → IsClosed B → Bornology.IsBounded B →
      ∀ (a : ℕ → H) (f : H → ℝ),
        (∀ q ∈ B, Tendsto (fun k => inner ℝ (a k) q) atTop (𝓝 (f q))) →
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
          ∀ K : Finset ℕ, (∀ k ∈ K, N ≤ k) →
            ∃ q ∈ B, ∀ k ∈ K, inner ℝ (a k) q ≤ valuesInf B (a k) + ε) →
        Tendsto (fun k => valuesInf B (a k)) atTop (𝓝 (sInf (f '' B))) := by
  sorry

end OMA.S_mo_468285
