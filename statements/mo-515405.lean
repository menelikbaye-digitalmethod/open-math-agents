import Mathlib

/-! Source: Tushar Halder, https://mathoverflow.net/questions/515405 (CC BY-SA).
The surjection q represents the orbit poset. Its order comparison is exactly
containment after applying an automorphism. For finite subgroups, mutual
comparison implies equal cardinality, hence equality up to an automorphism. -/

namespace OMA.S_mo_515405

theorem main : ∀ (p : ℕ), p.Prime → ∀ (G : Type) [AddCommGroup G] [Finite G] (n : ℕ),
    Nat.card G = p ^ n → ∃ (L : Type) (_ : DistribLattice L) (q : AddSubgroup G → L),
      Function.Surjective q ∧ ∀ A B, q A ≤ q B ↔ ∃ f : G ≃+ G, ∀ x ∈ A, f x ∈ B := by sorry

end OMA.S_mo_515405
