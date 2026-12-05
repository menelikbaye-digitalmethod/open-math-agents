import Mathlib

/-!
# Proper normal subgroups act freely on Hurwitz surfaces

Source: https://mathoverflow.net/questions/122015

Use the monodromy description of the action of the full automorphism group
on a Hurwitz surface. The three branch generators have orders 2, 3 and 7,
their product is one, and every nonidentity point stabilizer element is
conjugate to a nontrivial power of one of the branch generators.
-/

namespace OMA.S_mo_122015

def branchOrder : Fin 3 → ℕ := ![2, 3, 7]

structure HurwitzMonodromy (G C : Type*) [Group G] [MulAction G C] where
  inertia : Fin 3 → G
  inertia_order : ∀ i, orderOf (inertia i) = branchOrder i
  inertia_product : inertia 0 * inertia 1 * inertia 2 = 1
  generates : Subgroup.closure (Set.range inertia) = ⊤
  stabilizer : ∀ (x : C) (g : G), g • x = x → g ≠ 1 →
    ∃ (t : G) (i : Fin 3) (k : ℕ), 0 < k ∧ k < branchOrder i ∧
      g = t * inertia i ^ k * t⁻¹

theorem main :
    ∀ {G C : Type} [Group G] [MulAction G C], HurwitzMonodromy G C →
      ∀ (N : Subgroup G) [N.Normal], N ≠ ⊤ →
        ∀ (x : C) (g : G), g ∈ N → g • x = x → g = 1 := by
  sorry

end OMA.S_mo_122015
