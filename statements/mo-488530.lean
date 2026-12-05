import Mathlib

namespace OMA.S_mo_488530

/-- The additive localization Z[1/p] inside the rationals. -/
def localizedIntegers (p : ℕ) : AddSubgroup ℚ :=
  AddSubgroup.closure (Set.range fun k : ℕ => ((p : ℚ) ^ k)⁻¹)

abbrev RationalModIntegers := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

/-- The Prüfer p-group, realized as the p-primary torsion of Q/Z. -/
def pruferGroup (p : ℕ) : AddSubgroup RationalModIntegers :=
  AddSubgroup.closure {x | ∃ k : ℕ, (p ^ k) • x = 0}

/-- For an automorphism preserving F with Prüfer p quotient, the induced map
is a nonidentity p-adic unit congruent to 1 modulo p precisely when it is
nonidentity on the quotient and fixes every p-torsion element. -/
def ActsByNontrivialPrincipalUnit {H : Type} [AddCommGroup H]
    (p : ℕ) (F : AddSubgroup H) (α : H ≃+ H) : Prop :=
  F.map α.toAddMonoidHom = F ∧
    (∀ x : H, p • x ∈ F → α x - x ∈ F) ∧
    (∃ x : H, α x - x ∉ F)

/-- MathOverflow 488530. The proposed obstruction to a nontrivial induced
automorphism congruent to the identity on p-torsion. -/
theorem main :
    ∀ (p : ℕ), Nat.Prime p → Odd p →
      ∀ (H : AddSubgroup (localizedIntegers p × localizedIntegers p)) (F : AddSubgroup H),
        Nonempty (F ≃+ ℤ × ℤ) → Nonempty ((H ⧸ F) ≃+ pruferGroup p) →
        (∀ J : AddSubgroup H, Module.rank ℤ J = 1 → IsAddCyclic J) →
        ¬ ∃ α : H ≃+ H, ActsByNontrivialPrincipalUnit p F α := by
  sorry

end OMA.S_mo_488530
