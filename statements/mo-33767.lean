import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The fraction of groups with normal Hall subgroups

Source: https://mathoverflow.net/questions/33767 (2010).
Credit: @yhay81

The question asks for the fraction of groups of order `n` that have a normal Hall subgroup. In a
comment the asker refines a remark of Charles Matthews: "not all groups of order `2^k · 3` have a
normal Hall subgroup. But all groups of order `3^k · 2` have normal Hall subgroups."

Both parts of that remark are stated here:

* every finite group of order `3^k · 2` has a normal subgroup of order `3^k` (a normal Hall
  `{3}`-subgroup);
* the symmetric group `S₄ = Equiv.Perm (Fin 4)`, of order `2³ · 3`, has no normal subgroup of order
  `8` and none of order `3`, so it has no nontrivial proper normal Hall subgroup.

Not stated here: the asymptotic questions (the fraction or number of groups of order `n` with a
normal Hall subgroup).
-/

namespace OMA.S_mo_33767

/-- Groups of order `3^k · 2` have a normal Hall subgroup; `S₄` (order `2³ · 3`) has none. -/
theorem main :
    (∀ (G : Type) [Group G] [Finite G] (k : ℕ), Nat.card G = 3 ^ k * 2 →
      ∃ H : Subgroup G, H.Normal ∧ Nat.card H = 3 ^ k) ∧
    ¬ ∃ N : Subgroup (Equiv.Perm (Fin 4)), N.Normal ∧ (Nat.card N = 8 ∨ Nat.card N = 3) := by
  sorry

end OMA.S_mo_33767
