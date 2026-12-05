import Mathlib

/-!
# Subgroup of finite index in the derived subgroup

Source: https://mathoverflow.net/questions/461987 (2023).
Credit: @yhay81

Let `G` be a group such that the derived subgroup `G'` has a normal subgroup `H` of finite
index. Does there exist a subgroup of finite index in `G` whose derived subgroup is contained
in `H`?

Here `H` is a subgroup of `G` contained in `G' = commutator G`, normal in `G'` (that is,
`H.subgroupOf (commutator G)` is normal) and of finite index in `G'` (`H.relIndex (commutator G)`
is not zero). The derived subgroup of `K` is `⁅K, K⁆`. No finiteness assumption is made on `G`.
-/

namespace OMA.S_mo_461987

/-- If `H` is a normal subgroup of finite index of `G'`, some finite index subgroup `K` of `G`
has `⁅K, K⁆ ≤ H`. -/
theorem main :
    ∀ (G : Type) [Group G] (H : Subgroup G), H ≤ commutator G →
      (H.subgroupOf (commutator G)).Normal → H.relIndex (commutator G) ≠ 0 →
      ∃ K : Subgroup G, K.FiniteIndex ∧ ⁅K, K⁆ ≤ H := by
  sorry

end OMA.S_mo_461987
