import OMAReductions.R_oeis_a236102_R1

/-! Prepending a part 1 misses the one-part partition of m + 1. -/

theorem OMA.solution : OMA.R_oeis_a236102_R1.H2 := by
  intro m hm
  let f (p : Nat.Partition m) : Nat.Partition (m + 1) :=
    ⟨1 ::ₘ p.parts, by grind, by simp [p.parts_sum, add_comm]⟩
  refine Fintype.card_lt_of_injective_of_notMem f (fun p q h => ?_)
    (b := Nat.Partition.indiscrete (m + 1)) ?_
  · have hparts : 1 ::ₘ p.parts = 1 ::ₘ q.parts := congrArg Nat.Partition.parts h
    exact Nat.Partition.ext ((Multiset.cons_inj_right 1).mp hparts)
  · rintro ⟨p, hp⟩
    have hit : 1 ∈ (f p).parts := Multiset.mem_cons_self 1 _
    rw [hp, Nat.Partition.indiscrete_parts (by omega)] at hit
    simp at hit
    omega
