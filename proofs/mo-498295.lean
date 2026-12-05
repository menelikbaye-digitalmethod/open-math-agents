import OMAStatements.S_mo_498295

-- The two walks differ only in which leaf they visit between their trips to the center.
theorem OMA.solution : type_of% @OMA.S_mo_498295.main := by
  intro G good
  let walk (v : Fin 5) (h : G.Adj 0 v) : G.Walk 1 2 :=
    .cons (by decide : G.Adj 1 0) (.cons h (.cons h.symm (.cons (by decide) .nil)))
  have isGood (w : G.Walk 1 2) (hl : w.length = 4) (hc : w.support.toFinset.card = 4) :
      good w := by
    refine ⟨hl, ?_⟩
    rintro ⟨a, b, p, _, hp, hsub⟩
    have := Finset.card_le_card hsub
    have hs := List.toFinset_card_le p.support
    rw [p.length_support, hp] at hs
    omega
  refine ⟨SimpleGraph.isAcyclic_starGraph _, walk 3 (by decide), walk 4 (by decide),
    rfl, rfl, ?_, isGood _ rfl (by decide), isGood _ rfl (by decide)⟩
  intro h
  exact (by decide : (3 : Fin 5) ≠ 4) (congrArg (fun w : G.Walk 1 2 => w.support[2]!) h)
