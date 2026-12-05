import OMAStatements.S_mo_380950

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380950.main) := fun h ↦ by
  obtain ⟨x, y, z, m, n, e, p⟩ := h 1 1 1
  obtain rfl : z = -(x + y) := by omega
  induction' q : m.natAbs using Nat.strongRec with k I generalizing x y m
  obtain ⟨a, rfl | rfl⟩ := x.even_or_odd' <;> obtain ⟨b, rfl | rfl⟩ := y.even_or_odd' <;>
    obtain ⟨c, rfl | rfl⟩ := m.even_or_odd' <;>
    (first | refine I _ ?_ a b c ?_ (by linarith) ?_ rfl | ring_nf at e) <;> omega
