import Mathlib

/-!
# Verbal automorphisms versus inner power automorphisms

Source: https://mathoverflow.net/questions/334002
Credit: @marcusbuffett

An automorphism φ of a group G is verbal if there are n, elements a_0, …, a_n of G and signs
e_1, …, e_n ∈ {1, -1} with φ(t) = a_0 t^(e_1) a_1 ⋯ t^(e_n) a_n for all t. It is an inner power
automorphism if it is the composition of an inner automorphism with a universal power
automorphism t ↦ t^k, i.e. φ(t) = g t^k g⁻¹ for some g ∈ G and k ∈ ℤ (for an automorphism φ
of this form, t ↦ t^k is automatically an automorphism). Inner power automorphisms are verbal,
and the question asks whether every verbal automorphism is an inner power automorphism.

The statement refutes this.
-/

namespace OMA.S_mo_334002

theorem main : ¬ ∀ (G : Type) [Group G] (φ : G ≃* G),
    (∃ n : ℕ, ∃ a : Fin (n + 1) → G, ∃ e : Fin n → ℤ, (∀ i, e i = 1 ∨ e i = -1) ∧
      ∀ t : G, φ t = a 0 * (List.ofFn fun i : Fin n => t ^ e i * a i.succ).prod) →
    ∃ g : G, ∃ k : ℤ, ∀ t : G, φ t = g * t ^ k * g⁻¹ := by
  sorry

end OMA.S_mo_334002
