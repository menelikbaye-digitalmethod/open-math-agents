import OMAStatements.S_arxiv_1806_11265
import Mathlib

open OMA.S_arxiv_1806_11265

namespace X2W

open OMA.S_arxiv_1806_11265 Finset

/-- Parent map of the tree: `1 = v` is the root, `0 = u` and `2 = w` its children,
`3, 4, 5` hang at `u`, `6, ..., 10` at `v`, `11, 12, 13` at `w`. -/
def par : Fin 14 → Fin 14 := ![1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2]

def T : SimpleGraph (Fin 14) := SimpleGraph.fromRel fun a b => par a = b

theorem T_adj (a b : Fin 14) : T.Adj a b ↔ a ≠ b ∧ (par a = b ∨ par b = a) :=
  SimpleGraph.fromRel_adj _ a b

instance : DecidableRel T.Adj := fun a b => decidable_of_iff _ (T_adj a b).symm

theorem depth : ∀ a : Fin 14, a = 1 ∨ par a = 1 ∨ par (par a) = 1 := by decide

theorem par_ne : ∀ a : Fin 14, a ≠ 1 → par a ≠ a := by decide

theorem adj_par (a : Fin 14) (h : a ≠ 1) : T.Adj a (par a) :=
  (T_adj _ _).2 ⟨(par_ne a h).symm, Or.inl rfl⟩

theorem reach (a : Fin 14) : T.Reachable a 1 := by
  by_cases h1 : a = 1
  · subst h1; exact SimpleGraph.Reachable.refl _
  by_cases hp : par a = 1
  · rw [← hp]; exact (adj_par a h1).reachable
  have h : par (par a) = 1 := by
    rcases depth a with h | h | h
    · exact absurd h h1
    · exact absurd h hp
    · exact h
  exact (adj_par a h1).reachable.trans (by rw [← h]; exact (adj_par (par a) hp).reachable)

theorem T_conn : T.Connected := by
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => (reach u).trans (reach v).symm, ⟨0⟩⟩

theorem ex_other (s : Finset ℕ) (hs : s.card = 2) (c : ℕ) : ∃ x ∈ s, x ≠ c := by
  by_contra h
  push Not at h
  have hsub : s ⊆ {c} := fun x hx => by rw [mem_singleton]; exact h x hx
  have := card_le_card hsub
  rw [card_singleton] at this
  omega

theorem T_choosable : IsChoosable T 2 := by
  intro L hL
  have hx := fun v c => ex_other (L v) (hL v) c
  choose g hg1 hg2 using hx
  let f : Fin 14 → ℕ := fun a =>
    if a = 1 then g 1 0 else if par a = 1 then g a (g 1 0) else g a (g (par a) (g 1 0))
  have key : ∀ a, a ≠ 1 → f a ≠ f (par a) := by
    intro a ha
    by_cases hp : par a = 1
    · have e1 : f a = g a (g 1 0) := by simp only [f, if_neg ha, if_pos hp]
      have e2 : f (par a) = g 1 0 := by simp only [f, if_pos hp]
      rw [e1, e2]; exact hg2 _ _
    · have hpp : par (par a) = 1 := by
        rcases depth a with h | h | h
        · exact absurd h ha
        · exact absurd h hp
        · exact h
      have e1 : f a = g a (g (par a) (g 1 0)) := by simp only [f, if_neg ha, if_neg hp]
      have e2 : f (par a) = g (par a) (g 1 0) := by simp only [f, if_neg hp, if_pos hpp]
      rw [e1, e2]; exact hg2 _ _
  refine ⟨f, ?_, ?_⟩
  · intro a
    simp only [f]
    split_ifs with h1 h2
    · subst h1; exact hg1 _ _
    · exact hg1 _ _
    · exact hg1 _ _
  · intro u v huv
    rw [T_adj] at huv
    obtain ⟨hne, h | h⟩ := huv
    · have hu : u ≠ 1 := by
        intro e; subst e; exact hne (by rw [← h]; decide)
      rw [← h]; exact key u hu
    · have hv : v ≠ 1 := by
        intro e; subst e; exact hne (by rw [← h]; decide)
      rw [← h]; exact (key v hv).symm

def Xs : Finset (Fin 14) := {1, 3, 4, 5, 11, 12, 13}

theorem T_balanced : HasBalancedBipartition T := by
  refine ⟨Xs, ?_, by decide, by decide⟩
  decide

def L : Fin 14 → Finset ℕ :=
  ![{1, 3}, {1, 2}, {2, 3}, {2, 3}, {2, 3}, {2, 3}, {1, 2}, {1, 2}, {1, 2}, {1, 2}, {1, 2},
    {1, 3}, {1, 3}, {1, 3}]

theorem L_ok : IsAssignment L 2 := by
  unfold IsAssignment
  decide

theorem T_not_eq : ¬ IsEquitablyChoosable T 2 := by
  intro h
  obtain ⟨f, ⟨hm, hp⟩, hc⟩ := h L L_ok
  have hc' : ∀ c, (univ.filter fun v => f v = c).card ≤ 7 := by
    intro c; have := hc c; simpa using this
  have m : ∀ v, f v ∈ L v := hm
  have m0 : f 0 = 1 ∨ f 0 = 3 := by simpa [L] using m 0
  have m1 : f 1 = 1 ∨ f 1 = 2 := by simpa [L] using m 1
  have m2 : f 2 = 2 ∨ f 2 = 3 := by simpa [L] using m 2
  have q : ∀ v, v ≠ 1 → f v ≠ f (par v) := fun v hv => hp v (par v) (adj_par v hv)
  have mu : ∀ v : Fin 14, v = 3 ∨ v = 4 ∨ v = 5 → (f v = 2 ∨ f v = 3) ∧ f v ≠ f 0 := by
    intro v hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨by simpa [L] using m 3, q 3 (by decide)⟩
    · exact ⟨by simpa [L] using m 4, q 4 (by decide)⟩
    · exact ⟨by simpa [L] using m 5, q 5 (by decide)⟩
  have mv : ∀ v : Fin 14, v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 →
      (f v = 1 ∨ f v = 2) ∧ f v ≠ f 1 := by
    intro v hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simpa [L] using m 6, q 6 (by decide)⟩
    · exact ⟨by simpa [L] using m 7, q 7 (by decide)⟩
    · exact ⟨by simpa [L] using m 8, q 8 (by decide)⟩
    · exact ⟨by simpa [L] using m 9, q 9 (by decide)⟩
    · exact ⟨by simpa [L] using m 10, q 10 (by decide)⟩
  have mw : ∀ v : Fin 14, v = 11 ∨ v = 12 ∨ v = 13 → (f v = 1 ∨ f v = 3) ∧ f v ≠ f 2 := by
    intro v hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨by simpa [L] using m 11, q 11 (by decide)⟩
    · exact ⟨by simpa [L] using m 12, q 12 (by decide)⟩
    · exact ⟨by simpa [L] using m 13, q 13 (by decide)⟩
  have q0 : f 0 ≠ f 1 := q 0 (by decide)
  have q2 : f 2 ≠ f 1 := q 2 (by decide)
  rcases m1 with h1 | h1
  · -- color 2 is forced on 3, ..., 10
    have hsub : ({3, 4, 5, 6, 7, 8, 9, 10} : Finset (Fin 14)) ⊆
        univ.filter fun v => f v = 2 := by
      intro v hv
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have := mu 3 (by simp); omega
      · have := mu 4 (by simp); omega
      · have := mu 5 (by simp); omega
      · have := mv 6 (by simp); omega
      · have := mv 7 (by simp); omega
      · have := mv 8 (by simp); omega
      · have := mv 9 (by simp); omega
      · have := mv 10 (by simp); omega
    have := card_le_card hsub
    have := hc' 2
    have h8 : ({3, 4, 5, 6, 7, 8, 9, 10} : Finset (Fin 14)).card = 8 := by decide
    omega
  · -- color 1 is forced on 6, ..., 13
    have hsub : ({6, 7, 8, 9, 10, 11, 12, 13} : Finset (Fin 14)) ⊆
        univ.filter fun v => f v = 1 := by
      intro v hv
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have := mv 6 (by simp); omega
      · have := mv 7 (by simp); omega
      · have := mv 8 (by simp); omega
      · have := mv 9 (by simp); omega
      · have := mv 10 (by simp); omega
      · have := mw 11 (by simp); omega
      · have := mw 12 (by simp); omega
      · have := mw 13 (by simp); omega
    have := card_le_card hsub
    have := hc' 1
    have h8 : ({6, 7, 8, 9, 10, 11, 12, 13} : Finset (Fin 14)).card = 8 := by decide
    omega

end X2W

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1806_11265.main) := by
  intro h
  have := (h (Fin 14) X2W.T X2W.T_conn).2 ⟨X2W.T_choosable, X2W.T_balanced⟩
  exact X2W.T_not_eq this
