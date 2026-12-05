import Mathlib

/-! # How to define the Sobolev quotient space `H^s(Γ) / ℝ`

https://mathoverflow.net/questions/459641

The description only uses the real vector space structure of `H = H^s(Γ)`
and the embedding `k` sending a real number to the corresponding constant.
The fiber of a quotient element is its set of representatives.
-/
namespace OMA.S_mo_459641

theorem main : ∀ (H : Type*) [AddCommGroup H] [Module ℝ H]
    (k : ℝ →ₗ[ℝ] H), Function.Injective k →
    (∀ q : H ⧸ k.range, ∃ u : H,
      {v : H | k.range.mkQ v = q} = Set.range (fun c : ℝ => u + k c)) ∧
    (∀ u v : H, k.range.mkQ u = k.range.mkQ v ↔ ∃ c : ℝ, v = u + k c) ∧
    Set.range (fun p : H × ℝ => p.1 + k p.2) = Set.univ := by
  sorry

end OMA.S_mo_459641
