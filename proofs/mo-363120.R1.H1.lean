import OMAReductions.R_mo_363120_R1
import Mathlib

/- Step H1 of the reduction mo-363120.R1: a start on the diagonal, first move up or right.
The second player answers with the other of the two moves, so the token is back on the diagonal
one step higher. The diagonal square below is visited, so the first player can again only move
up or right. Every visited square other than the token lies in the lower left box, so the
diagonal ahead is always fresh. In the top right corner the first player has no move. -/

namespace OMA.P_mo_363120_R1_H1
open OMA.S_mo_363120

/-- The token is on a side square of the diagonal position `j`, the second player is to move. -/
theorem run (k : ℕ) : ∀ (m j : ℕ), j + m = 2 * k → ∀ (p : Square k) (V : Finset (Square k)),
    ((p.1.val = j ∧ p.2.val = j + 1) ∨ (p.1.val = j + 1 ∧ p.2.val = j)) → p ∈ V →
    (∀ v ∈ V, v ≠ p → v.1.val ≤ j ∧ v.2.val ≤ j) →
    (∃ d ∈ V, d.1.val = j ∧ d.2.val = j) → Winning k p V := by
  intro m
  induction m with
  | zero =>
    intro j hj p V hside _ _ _
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    omega
  | succ m ih =>
    intro j hj p V hside hpV hV hd
    obtain ⟨d, hdV, hd1, hd2⟩ := hd
    have hjlt : j + 1 < 2 * k + 1 := by omega
    have hq : ((⟨j + 1, hjlt⟩, ⟨j + 1, hjlt⟩) : Square k) ∉ V := by
      intro hqV
      have hne : ((⟨j + 1, hjlt⟩, ⟨j + 1, hjlt⟩) : Square k) ≠ p := by
        intro h
        have e1 : j + 1 = p.1.val := by rw [← h]
        have e2 : j + 1 = p.2.val := by rw [← h]
        omega
      have hb := hV _ hqV hne
      have hb1 : j + 1 ≤ j := hb.1
      omega
    refine Winning.step (q := (⟨j + 1, hjlt⟩, ⟨j + 1, hjlt⟩)) ?_ hq ?_
    · rcases hside with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr (Or.inr ⟨by simp [a], Fin.ext (by simp [b])⟩)
      · exact Or.inr (Or.inl ⟨Fin.ext (by simp [a]), by simp [b]⟩)
    · intro r hr hrf
      have key : ∀ v ∈ insert r (insert ((⟨j + 1, hjlt⟩, ⟨j + 1, hjlt⟩) : Square k) V), v ≠ r →
          v.1.val ≤ j + 1 ∧ v.2.val ≤ j + 1 := by
        intro v hv hvr
        rcases Finset.mem_insert.mp hv with h | h
        · exact absurd h hvr
        rcases Finset.mem_insert.mp h with h | h
        · subst h
          exact ⟨le_refl _, le_refl _⟩
        · by_cases hvp : v = p
          · subst hvp
            rcases hside with ⟨a', b'⟩ | ⟨a', b'⟩ <;> omega
          · have hb := hV v h hvp
            omega
      have diag : ∃ d ∈ insert r (insert ((⟨j + 1, hjlt⟩, ⟨j + 1, hjlt⟩) : Square k) V),
          d.1.val = j + 1 ∧ d.2.val = j + 1 :=
        ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl, rfl⟩
      rcases hr with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exfalso
        apply hrf
        have a' : r.1.val + 1 = j + 1 := a
        have b' : r.2.val + 1 = j + 1 := b
        have hrd : r = d := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        rw [hrd]
        exact Finset.mem_insert_of_mem hdV
      · have a' : r.1.val = j + 1 := by rw [a]
        have b' : r.2.val = j + 1 + 1 := b
        exact ih (j + 1) (by omega) r _ (Or.inl ⟨a', b'⟩) (Finset.mem_insert_self _ _) key diag
      · have a' : r.1.val = j + 1 + 1 := a
        have b' : r.2.val = j + 1 := by rw [b]
        exact ih (j + 1) (by omega) r _ (Or.inr ⟨a', b'⟩) (Finset.mem_insert_self _ _) key diag

end OMA.P_mo_363120_R1_H1

open OMA.S_mo_363120 OMA.P_mo_363120_R1_H1 in
theorem OMA.solution : OMA.R_mo_363120_R1.H1 := by
  intro k start first hdiag hfirst
  have hlt := start.1.isLt
  refine run k (2 * k - start.1.val) start.1.val (by omega) first {start, first} ?_ (by simp) ?_ ?_
  · rcases hfirst with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨by rw [a], by omega⟩
    · exact Or.inr ⟨a, by rw [b]; omega⟩
  · intro v hv hvf
    rcases Finset.mem_insert.mp hv with h | h
    · subst h
      exact ⟨le_refl _, by omega⟩
    · exact absurd (Finset.mem_singleton.mp h) hvf
  · exact ⟨start, by simp, rfl, hdiag.symm⟩
