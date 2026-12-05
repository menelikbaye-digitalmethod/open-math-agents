import OMAStatements.S_oeis_a319303

open OMA.S_oeis_a319303 in
-- Induct on the Collatz stopping time: every node reachable from v is reachable from the root,
-- since v is a child of collatz v in the tree (one encoding step from collatz v lands on v).
theorem OMA.solution : type_of% @OMA.S_oeis_a319303.main := by
  intro hC m hm
  obtain ⟨t, ht⟩ := hC m hm
  suffices ∀ T v, collatz^[T] v = 1 → ∀ r, ∃ n, walk n 1 = walk r v by simpa [a, walk] using this t m ht 0
  refine fun T => T.rec (by rintro v rfl r; exact ⟨r, rfl⟩) fun T ih v h r => ?_
  obtain rfl | h1 := eq_or_ne v 1
  · exact ⟨r, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, walk s (collatz v) = walk r v := by
    obtain ⟨u, rfl | rfl⟩ := Nat.even_or_odd' v <;> simp [collatz]
    · refine if hb : 4 < u ∧ (u + 2) % 6 = 0 then ⟨2 * r + 1, ?_⟩ else ⟨r + 1, ?_⟩ <;> simp [walk, hb]
    · exact ⟨2 * r + 2, by rw [walk, if_pos (by omega)]; simp; congr 1; omega⟩
  exact hs ▸ ih _ h s
