import OMAStatements.S_oeis_a376118

namespace OMA.R_oeis_a376118_R3
open OMA.S_oeis_a376118

private theorem count_cut (lo hi : Nat) (ord : lo ≤ hi) :
    Set.ncard {p : Nat | IsTerm p ∧ p < hi} =
    Set.ncard {p : Nat | IsTerm p ∧ p < lo} +
    Set.ncard {p : Nat | IsTerm p ∧ lo ≤ p ∧ p < hi} := by
  have u : {p : Nat | IsTerm p ∧ p < hi} =
      {p : Nat | IsTerm p ∧ p < lo} ∪ {p : Nat | IsTerm p ∧ lo ≤ p ∧ p < hi} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hp,hb⟩
      by_cases h : p < lo
      · exact Or.inl ⟨hp,h⟩
      · exact Or.inr ⟨hp,by omega,hb⟩
    · rintro (⟨hp,hb⟩ | ⟨hp,_,hb⟩)
      · exact ⟨hp,by omega⟩
      · exact ⟨hp,hb⟩
  rw [u]
  apply Set.ncard_union_eq
  · apply Set.disjoint_left.mpr
    intro p hp hq
    exact (Nat.not_le_of_lt hp.2) hq.2.1
  · exact (Set.finite_lt_nat lo).subset (fun _ h => h.2)
  · exact (Set.finite_lt_nat hi).subset (fun _ h => h.2.2)

/-- Construct enough genuine singleton prime patterns in four disjoint ranges. -/
def H1 : Prop :=
  92 ≤ Set.ncard {p : Nat | IsTerm p ∧ p < 100^9} ∧
  157 ≤ Set.ncard {p : Nat | IsTerm p ∧ 100^9 ≤ p ∧ p < 100^10} ∧
  167 ≤ Set.ncard {p : Nat | IsTerm p ∧ 100^10 ≤ p ∧ p < 100^11} ∧
  677 ≤ Set.ncard {p : Nat | IsTerm p ∧ 100^11 ≤ p ∧ p < 100^12}

/-- A single upper bound for the entire search. -/
def H2 : Prop := Set.ncard {p : Nat | IsTerm p ∧ p < 100^12} ≤ 1093

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a376118.main := by
  intro lower upper
  obtain ⟨a,b,c,d⟩ := lower
  change Set.ncard {p : Nat | IsTerm p ∧ p < 100^12} ≤ 1093 at upper
  have x := count_cut (100^9) (100^10) (by decide)
  have y := count_cut (100^10) (100^11) (by decide)
  have z := count_cut (100^11) (100^12) (by decide)
  exact ⟨by omega, by omega, by omega, by omega⟩

end OMA.R_oeis_a376118_R3
