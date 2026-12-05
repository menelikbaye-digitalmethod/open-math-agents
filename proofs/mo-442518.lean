import OMAStatements.S_mo_442518

/-! Disproof by Miklethun's 8-vertex digraph (MathOverflow answer 486337), stored as a bit matrix (bit `8a+b` = arc `a → b`): `B` checks by `decide` that it stays strong after deleting at most one vertex (walks of at most 3 arcs), `K` that a path from 0 not ending at 1 is stuck after 3 arcs, so no 0-1 path has 3 or more arcs although all degrees are at least 3. -/
open OMA.S_mo_442518 Relation

abbrev G : Digraph (Fin 8) := ⟨fun a b => Nat.testBit 0x49891525C333FD0E (8*a.1+b)⟩

abbrev R (S : Finset (Fin 8)) (a b : Fin 8) := G.Adj a b ∧ a ∉ S ∧ b ∉ S

set_option synthInstance.maxSize 200 in
theorem B : ∀ S : Finset (Fin 8), S.card < 2 → ∀ u v, u ∉ S → v ∉ S →
    ∃ c d, (u = c ∨ R S u c) ∧ (c = d ∨ R S c d) ∧ (d = v ∨ R S d v) := by decide +kernel

theorem K : ∀ s a b c t : Fin 8, s = 0 → t = 1 → G.Adj s a → G.Adj a b → G.Adj b c →
    a = t ∨ b = s ∨ b = t ∨ c = s ∨ c = a ∨ c ≠ t ∧ ∀ d, G.Adj c d → d = s ∨ d = a ∨ d = b := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442518.main) := fun h => by
  have r {S a b} : a = b ∨ R S a b → ReflTransGen (R S) a b := (·.elim (· ▸ .refl) .single)
  obtain ⟨l, hl, p, hi, hs, ht, he⟩ := h (Fin 8) G 3 (by decide) ⟨by decide, fun S h a b x y =>
    let ⟨_, _, m, n, o⟩ := B S h a b x y; ((r m).trans (r n)).trans (r o)⟩ (by decide +kernel) 0 1 (by decide)
  obtain e|e|e|e|e|⟨u, v⟩ := K _ _ _ _ _ hs ht (he ⟨0, by omega⟩) (he ⟨1, by omega⟩) (he ⟨2, by omega⟩)
  iterate 5 simp [hi.eq_iff, Fin.ext_iff] at e <;> omega
  simp [hi.eq_iff, Fin.ext_iff] at u
  simpa [hi.eq_iff, Fin.ext_iff] using v _ (he ⟨3, by omega⟩)
