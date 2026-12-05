import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Finiteness
import Mathlib.Tactic

/-! An explicit descending chain for a finitely generated residually finite
group, hence for a finitely generated nilpotent group by residual finiteness.
At stage n intersect the kernels of all actions on fewer than n points.

Source: https://mathoverflow.net/questions/418065
-/

namespace OMA.S_mo_418065

def actionKernel (G : Type) [Group G] (n : ℕ) : Subgroup G :=
  ⨅ a : (k : Fin n) × (G →* Equiv.Perm (Fin k.val)), a.2.ker

theorem main : ∀ (G : Type) [Group G] [Group.FG G] [Group.ResiduallyFinite G],
    actionKernel G 0 = ⊤ ∧ Antitone (actionKernel G) ∧
    (∀ n, (actionKernel G n).Normal ∧ (actionKernel G n).FiniteIndex) ∧
    (⨅ n, actionKernel G n) = ⊥ := by sorry

end OMA.S_mo_418065
