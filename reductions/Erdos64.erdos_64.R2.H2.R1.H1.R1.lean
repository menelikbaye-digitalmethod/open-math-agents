import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1

-- Reduction Erdos64.erdos_64.R2.H2.R1.H1.R1: bow-tie split of the extremal biregular branch.
namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    15 ≤ n →
    3 ∣ n →
    2 * n = 3 * (univ.filter (fun x => G.degree x = 3)).card →
    (∀ x, G.degree x = 3 ∨ G.degree x = 4) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ y, G.degree y = 3 → ((G.neighborFinset y).filter (fun z => G.degree z = 3)).card = 1) →
    (∀ a, G.degree a = 3 →
      ∃ b v, G.degree b = 3 ∧ G.degree v = 4 ∧ G.Adj a b ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 8 ⊑ G →
    (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
    (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ e : Fin (2 * m) ↪ Fin n,
      (∀ i, G.Adj (e i) (e (i + 1))) →
      ¬ (∀ i : Fin m, G.Adj (e ⟨2 * i.val, by omega⟩)
        (e ⟨2 * (i + 1).val, by have := (i + 1).isLt; omega⟩))) →
    (∀ v, G.degree v = 4 → ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧
      ∀ c d, G.Adj v c → G.Adj v d → G.Adj c d → (c = a ∧ d = b) ∨ (c = b ∧ d = a)) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    15 ≤ n →
    3 ∣ n →
    2 * n = 3 * (univ.filter (fun x => G.degree x = 3)).card →
    (∀ x, G.degree x = 3 ∨ G.degree x = 4) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ y, G.degree y = 3 → ((G.neighborFinset y).filter (fun z => G.degree z = 3)).card = 1) →
    (∀ a, G.degree a = 3 →
      ∃ b v, G.degree b = 3 ∧ G.degree v = 4 ∧ G.Adj a b ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 8 ⊑ G →
    (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
    (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ e : Fin (2 * m) ↪ Fin n,
      (∀ i, G.Adj (e i) (e (i + 1))) →
      ¬ (∀ i : Fin m, G.Adj (e ⟨2 * i.val, by omega⟩)
        (e ⟨2 * (i + 1).val, by have := (i + 1).isLt; omega⟩))) →
    (∃ v a b c d : Fin n, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧ G.Adj v c ∧ G.Adj v d ∧ G.Adj c d ∧
      c ≠ a ∧ c ≠ b) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Without a bow-tie, counting cubic vertices against apexes puts every degree-4 vertex on a triangle. -/
theorem apex_exists {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hcount : 2 * n = 3 * (univ.filter (fun x => G.degree x = 3)).card)
    (hdeg : ∀ x, G.degree x = 3 ∨ G.degree x = 4)
    (hapex : ∀ a, G.degree a = 3 →
      ∃ b v, G.degree b = 3 ∧ G.degree v = 4 ∧ G.Adj a b ∧ G.Adj v a ∧ G.Adj v b)
    (hnb : ¬ ∃ v a b c d : Fin n, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧ G.Adj v c ∧ G.Adj v d ∧
      G.Adj c d ∧ c ≠ a ∧ c ≠ b)
    (w : Fin n) (hw : G.degree w = 4) : ∃ a b, G.Adj w a ∧ G.Adj w b ∧ G.Adj a b := by
  by_contra hno
  let f : Fin n → Fin n := fun a =>
    if h : G.degree a = 3 then (hapex a h).choose_spec.choose else a
  have hf : ∀ a, G.degree a = 3 →
      G.degree (f a) = 4 ∧ ∃ b, G.Adj (f a) a ∧ G.Adj (f a) b ∧ G.Adj a b := by
    intro a h
    have hs := (hapex a h).choose_spec.choose_spec
    have fe : f a = (hapex a h).choose_spec.choose := dif_pos h
    rw [fe]
    exact ⟨hs.2.1, _, hs.2.2.2.1, hs.2.2.2.2, hs.2.2.1⟩
  have himg : (univ.filter (fun x => G.degree x = 3)).image f ⊆
      (univ.filter (fun x => G.degree x = 4)).erase w := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨h4, b, g1, g2, g3⟩ := hf a (Finset.mem_filter.1 ha).2
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, h4⟩⟩
    intro e
    rw [e] at g1 g2
    exact hno ⟨a, b, g1, g2, g3⟩
  have hfib : ∀ v ∈ (univ.filter (fun x => G.degree x = 3)).image f,
      ((univ.filter (fun x => G.degree x = 3)).filter fun x => f x = v).card ≤ 2 := by
    intro v hv
    obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨-, b0, h1, h2, h3⟩ := hf a0 (Finset.mem_filter.1 ha0).2
    have sub : ((univ.filter (fun x => G.degree x = 3)).filter fun x => f x = f a0) ⊆ {a0, b0} := by
      intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨haS, hfa⟩ := ha
      obtain ⟨-, b, g1, g2, g3⟩ := hf a (Finset.mem_filter.1 haS).2
      rw [hfa] at g1 g2
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne
      push_neg at hne
      exact hnb ⟨f a0, a0, b0, a, b, h1, h2, h3, g1, g2, g3, hne.1, hne.2⟩
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  have c1 := Finset.card_le_mul_card_image _ 2 hfib
  have c2 := Finset.card_le_card himg
  have hwm : w ∈ univ.filter (fun x => G.degree x = 4) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩
  have c3 := Finset.card_erase_of_mem hwm
  have c4 : 0 < (univ.filter (fun x => G.degree x = 4)).card := Finset.card_pos.2 ⟨w, hwm⟩
  have c5 : (univ.filter (fun x => G.degree x = 3)).card +
      (univ.filter (fun x => G.degree x = 4)).card = n := by
    have key := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun x => G.degree x = 3)
    rw [Finset.card_univ, Fintype.card_fin] at key
    have e : (univ.filter (fun x => ¬ G.degree x = 3)) = univ.filter (fun x => G.degree x = 4) := by
      apply Finset.filter_congr
      intro x _
      rcases hdeg x with h | h <;> omega
    rw [e] at key
    exact key
  omega

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1.H1 := by
  intro h1 h2 n G inst conn h15 h3n hcount hdeg hind hmatch hapex hc4 hc8 hcut hdet
  by_cases hb : ∃ v a b c d : Fin n, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧ G.Adj v c ∧ G.Adj v d ∧
      G.Adj c d ∧ c ≠ a ∧ c ≠ b
  · exact h2 n G conn h15 h3n hcount hdeg hind hmatch hapex hc4 hc8 hcut hdet hb
  · refine h1 n G conn h15 h3n hcount hdeg hind hmatch hapex hc4 hc8 hcut hdet ?_
    intro v hv
    obtain ⟨a, b, va, vb, ab⟩ := apex_exists G hcount hdeg hapex hb v hv
    refine ⟨a, b, va, vb, ab, ?_⟩
    intro c d vc vd cd
    have hc : c = a ∨ c = b := by
      by_contra hne
      push_neg at hne
      exact hb ⟨v, a, b, c, d, va, vb, ab, vc, vd, cd, hne.1, hne.2⟩
    have hd : d = a ∨ d = b := by
      by_contra hne
      push_neg at hne
      exact hb ⟨v, a, b, d, c, va, vb, ab, vd, vc, cd.symm, hne.1, hne.2⟩
    have ncd := cd.ne
    rcases hc with h | h <;> rcases hd with g | g
    · exact absurd (h.trans g.symm) ncd
    · exact Or.inl ⟨h, g⟩
    · exact Or.inr ⟨h, g⟩
    · exact absurd (h.trans g.symm) ncd

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1
