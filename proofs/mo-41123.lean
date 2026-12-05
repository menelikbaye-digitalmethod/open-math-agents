import OMAStatements.S_mo_41123
import Mathlib

private theorem other {α : Type} [DecidableEq α] (s : Finset α) (hs : s.card = 2) (w : α)
    (hw : w ∈ s) : ∃ u, u ≠ w ∧ s = {w, u} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact ⟨y, hxy.symm, rfl⟩
  · exact ⟨x, hxy, Finset.pair_comm _ _⟩

private theorem key {α : Type} [DecidableEq α] (s : Finset α) (hs : s.card = 2) (a b c : α)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (h1 : (s ∩ {a, b}).Nonempty)
    (h2 : (s ∩ {b, c}).Nonempty) (h3 : (s ∩ {a, c}).Nonempty) : s ⊆ {a, b, c} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs
  obtain ⟨z1, hz1⟩ := h1
  obtain ⟨z2, hz2⟩ := h2
  obtain ⟨z3, hz3⟩ := h3
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2 hz3
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  grind

private theorem meet {α : Type} [DecidableEq α] (s : Finset α) (a b : α) (ha : a ∉ s)
    (h : (s ∩ {a, b}).Nonempty) : b ∈ s := by
  obtain ⟨z, hz⟩ := h
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with ⟨hz, rfl | rfl⟩
  · exact absurd hz ha
  · exact hz

theorem OMA.solution : type_of% @OMA.S_mo_41123.main := by
  intro α ι _ E hne hcard hint
  obtain ⟨i0⟩ := hne
  obtain ⟨a, b, hab, hE0⟩ := Finset.card_eq_two.mp (hcard i0)
  by_cases hA : ∀ i, a ∈ E i
  · exact Or.inl ⟨a, hA⟩
  push_neg at hA
  obtain ⟨j, hj⟩ := hA
  have hbj : b ∈ E j := meet (E j) a b hj (by rw [← hE0]; exact hint j i0)
  obtain ⟨c, hcb, hEj⟩ := other (E j) (hcard j) b hbj
  have hca : c ≠ a := by
    rintro rfl; exact hj (by rw [hEj]; simp)
  by_cases hB : ∀ i, b ∈ E i
  · exact Or.inl ⟨b, hB⟩
  push_neg at hB
  obtain ⟨k, hk⟩ := hB
  have hak : a ∈ E k := by
    have := meet (E k) b a hk (by rw [Finset.pair_comm, ← hE0]; exact hint k i0)
    exact this
  have hck : c ∈ E k := meet (E k) b c hk (by rw [← hEj]; exact hint k j)
  obtain ⟨u, hua, hEk⟩ := other (E k) (hcard k) a hak
  have hcu : c = u := by
    rw [hEk] at hck
    simp only [Finset.mem_insert, Finset.mem_singleton] at hck
    rcases hck with h | h
    · exact absurd h hca
    · exact h
  subst hcu
  refine Or.inr ⟨a, b, c, fun i => key (E i) (hcard i) a b c hab hcb.symm hca.symm ?_ ?_ ?_⟩
  · rw [← hE0]; exact hint i i0
  · rw [← hEj]; exact hint i j
  · rw [← hEk]; exact hint i k
