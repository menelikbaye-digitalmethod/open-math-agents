import Mathlib

/-!
# Bounded generation by cyclic subgroups in every order

Source: https://mathoverflow.net/questions/136188
Credit: @lozeio (Codex)

The source asks for an example beyond the virtually polycyclic groups. A single
finite family of cyclic subgroups must work in every order. Their generators
are fixed before the order and the target element are chosen.
-/

namespace OMA.S_mo_136188

/-- A finite subnormal series from the whole group to the identity, with
cyclic factors. The values after the end of the series are immaterial. -/
def Polycyclic (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (H : ℕ → Subgroup G), H 0 = ⊤ ∧ H n = ⊥ ∧
    ∀ i < n, H (i + 1) ≤ H i ∧
      ∃ h : ((H (i + 1)).subgroupOf (H i)).Normal,
        letI := h
        IsCyclic ((H i) ⧸ (H (i + 1)).subgroupOf (H i))

/-- Each exponent independently selects an element of its cyclic factor. -/
def AllOrders (G : Type*) [Group G] : Prop :=
  ∃ (k : ℕ) (g : Fin k → G), ∀ (σ : Equiv.Perm (Fin k)) (x : G),
    ∃ e : Fin k → ℤ, (List.ofFn (fun i => g (σ i) ^ e i)).prod = x

theorem main : ∃ (G : Type) (_ : Group G), Group.FG G ∧ AllOrders G ∧
    ¬ ∃ H : Subgroup G, H.FiniteIndex ∧ Polycyclic H := by
  sorry

end OMA.S_mo_136188
