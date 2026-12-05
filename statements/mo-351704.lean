import Mathlib

/-!
# Detecting solvability of automorphism groups of finite p-groups

Source: https://mathoverflow.net/questions/351704

For the p-group case singled out in the question, the Frattini
quotient is elementary abelian. By the Burnside basis theorem,
each tuple lifting a basis of this quotient generates the group.
The kernel of the automorphism action on the quotient acts freely
on these tuples. Their number is a power of p, so the kernel is a
p-group and solvability is equivalent to solvability of the image.
-/

namespace OMA.S_mo_351704

theorem main :
    ∀ (p : ℕ), p.Prime →
      ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
        ∃ ρ : MulAut G →* MulAut (G ⧸ frattini G),
          (∀ (α : MulAut G) (x : G),
            ρ α (QuotientGroup.mk x) = QuotientGroup.mk (α x)) ∧
          IsPGroup p ρ.ker ∧
          (Group.IsSolvable (MulAut G) ↔ Group.IsSolvable ρ.range) := by
  sorry

end OMA.S_mo_351704
