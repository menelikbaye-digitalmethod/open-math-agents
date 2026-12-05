import OMAStatements.S_mo_417769
import Mathlib

open SimpleGraph OMA.S_mo_417769

private def hubGraph : SimpleGraph ℕ := SimpleGraph.fromRel (fun x y => x = 0 ∨ y = 0)

private lemma legs (x : ℕ) : ∃ p : hubGraph.Walk x 0, p.length ≤ 1 := by
  by_cases h : x = 0
  · subst x; exact ⟨.nil, by decide⟩
  · have a : hubGraph.Adj x 0 := (SimpleGraph.fromRel_adj _ _ _).mpr ⟨h, Or.inl (Or.inr rfl)⟩
    exact ⟨.cons a .nil, le_rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_417769.main := by
  rintro ⟨E, agree, inv⟩
  have paths (x y : ℕ) : ∃ p : hubGraph.Walk x y, p.length ≤ 2 := by
    obtain ⟨p,h⟩ := legs x
    obtain ⟨q,j⟩ := legs y
    refine ⟨p.append q.reverse, ?_⟩
    simp only [Walk.length_append, Walk.length_reverse]
    omega
  have sc : hubGraph.Connected := ⟨fun x y => ⟨(paths x y).choose⟩⟩
  let K : SimpleGraph ℕ := ⊤
  have kc : K.Connected := by
    constructor
    intro x y
    by_cases h : x = y
    · subst y; exact ⟨.nil⟩
    · exact ⟨.cons (by simpa [K] using h) .nil⟩
  have eqv := inv ℕ ℕ hubGraph K sc kc (Equiv.refl _) (by
    refine ⟨2, fun x y => ?_⟩
    obtain ⟨p,h⟩ := paths x y
    have hs := SimpleGraph.dist_le p
    have hk : K.dist x y ≤ 1 := by
      by_cases h : x = y
      · subst y; simp
      · have ha : K.Adj x y := by simpa [K] using h
        exact (SimpleGraph.dist_eq_one_iff_adj.mpr ha).le
    simp only [Equiv.refl_apply]
    omega)
  have kr : HasRay K := ⟨id, Function.injective_id, fun n => by simp [K]⟩
  obtain ⟨p, inj, adj⟩ := (agree _ _ sc).mp (eqv.mpr ((agree _ _ kc).mpr kr))
  have hz (n : ℕ) : p n = 0 ∨ p (n+1) = 0 := by
    have h := (SimpleGraph.fromRel_adj _ _ _).mp (adj n)
    change _ ∧ ((p n = 0 ∨ p (n+1) = 0) ∨ (p (n+1) = 0 ∨ p n = 0)) at h
    tauto
  rcases hz 0 with h | h <;> rcases hz 2 with j | j <;> have := inj (h.trans j.symm) <;> omega
