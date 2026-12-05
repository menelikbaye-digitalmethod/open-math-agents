import Mathlib

/-!
# A perfect group with Prüfer center and an automorphism of infinite order on the center

Source: https://mathoverflow.net/questions/317678
Credit: @NicholasWierenga
-/

namespace OMA.S_mo_317678

/-- The Prüfer p-group as the p-power torsion subgroup of ℚ modulo ℤ. -/
def pruefer (p : ℕ) : AddSubgroup (AddCircle (1 : ℚ)) where
  carrier := {a | ∃ n : ℕ, (p ^ n) • a = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨m, ha⟩ ⟨n, hb⟩
    refine ⟨m + n, ?_⟩
    have ha' : (p ^ (m + n)) • a = 0 := by
      simp [pow_add, mul_nsmul, ha]
    have hb' : (p ^ (m + n)) • b = 0 := by
      simp [Nat.add_comm m n, pow_add, mul_nsmul, hb]
    simp [ha', hb']
  neg_mem' := by
    rintro a ⟨n, ha⟩
    exact ⟨n, by simp [ha]⟩

/-- An unrestricted direct product of an infinite family of finite simple groups. -/
def isInfiniteProductOfFiniteSimpleGroups (Q : Type) [Group Q] : Prop :=
  ∃ (ι : Type) (H : ι → Type) (groups : ∀ i, Group (H i)),
    letI := groups
    Infinite ι ∧
      (∀ i, letI := groups i; Finite (H i) ∧ IsSimpleGroup (H i)) ∧
      Nonempty (Q ≃* (∀ i, H i))

/-- A perfect group with the specified center, central quotient, and action on the center. -/
theorem main :
    ∃ (G : Type) (group : Group G),
      letI := group
      commutator G = ⊤ ∧
        (∃ p : ℕ, p.Prime ∧ Nonempty (Subgroup.center G ≃* Multiplicative (pruefer p))) ∧
        ((Infinite (G ⧸ Subgroup.center G) ∧ IsSimpleGroup (G ⧸ Subgroup.center G)) ∨
          isInfiniteProductOfFiniteSimpleGroups (G ⧸ Subgroup.center G)) ∧
        ∃ α : MulAut G, ∀ m : ℕ, 0 < m →
          ∃ z : Subgroup.center G, (α ^ m) (z : G) ≠ (z : G) := by
  sorry

end OMA.S_mo_317678
