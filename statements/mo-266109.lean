import Mathlib

namespace OMA.S_mo_266109

theorem main :
    ∀ {p : ℕ} (hp : Nat.Prime p)
      {I G : Type*} [Group I] [Group G] [Fintype G]
      (P : Subgroup I) [P.Normal] [Fintype P]
      (hP : IsPGroup p P)
      (hquot : IsCyclic (I ⧸ P))
      (hcop : Nat.Coprime p (Fintype.card G))
      (f : I →* G),
    IsCyclic f.range := by
  sorry

end OMA.S_mo_266109
