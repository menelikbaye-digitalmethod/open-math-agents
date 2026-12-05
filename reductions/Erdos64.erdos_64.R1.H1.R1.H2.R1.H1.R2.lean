import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R1

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R2
open SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x y : V),
    x ≠ y → ¬ G.Adj x y → G.degree x = 2 → G.degree y = 2 →
    (∀ v, v ≠ x → v ≠ y → G.degree v = 3) →
    (∀ (S : Set V), S.Nonempty → Sᶜ.Nonempty → ∀ a b : V,
      ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ ((x ∈ S ↔ y ∈ S) → s(u,v) ≠ s(a,b))) →
    ∃ (p : Bool) (a b : V) (S : ℕ → Finset (Sym2 V)) (w : ℕ → ℕ)
      (m lo h j k : ℕ), a ≠ b ∧ 2 ≤ k ∧ 0 < h ∧
      (p = true → a = x ∧ b = y) ∧ (p = false → G.Adj a b) ∧
      (∀ i ≤ m, S i ⊆ G.edgeFinset ∧ (p = false → s(a,b) ∉ S i) ∧
        (∀ v : V, Odd ((S i).filter fun e => v ∈ e).card ↔ v = a ∨ v = b) ∧
        (∀ T ⊆ S i, (∀ v : V, Even (T.filter fun e => v ∈ e).card) → T = ∅) ∧
        (S i).card + (if p then 2 else 1) = lo + h * w i) ∧
      w 0 ≤ j ∧ j ≤ w m ∧ (∀ i < m, w (i+1) ≤ w i + 1) ∧ lo + h*j = 2^k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (a b : V) (S : Finset (Sym2 V)), a ≠ b → S ⊆ G.edgeFinset →
    (∀ v : V, Odd (S.filter fun e => v ∈ e).card ↔ v = a ∨ v = b) →
    (∀ T ⊆ S, (∀ v : V, Even (T.filter fun e => v ∈ e).card) → T = ∅) →
    (∃ q : G.Walk a b, q.IsPath ∧ q.length = S.card) ∧
    (G.Adj a b → s(a,b) ∉ S → ∃ c : G.Walk a a, c.IsCycle ∧ c.length = S.card+1)

private theorem hit (w : ℕ → ℕ) (m j : ℕ) (first : w 0 ≤ j) (last : j ≤ w m)
    (step : ∀ i < m, w (i+1) ≤ w i+1) : ∃ i ≤ m, w i = j := by
  induction m with
  | zero => exact ⟨0, le_rfl, by omega⟩
  | succ n ih =>
    by_cases doneAt : j ≤ w n
    · obtain ⟨i, hi, eq⟩ := ih doneAt (fun t ht => step t (by omega))
      exact ⟨i, by omega, eq⟩
    · have one := step n (by omega)
      exact ⟨n+1, le_rfl, by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1.H1 := by
  intro span decode V G _ _ x y hxy hna hx hy hd hc
  obtain ⟨p, a, b, S, w, m, lo, h, j, k, hab, hk, _, terms, chord, cert,
    first, last, step, power⟩ := span V G x y hxy hna hx hy hd hc
  obtain ⟨i, hi, eq⟩ := hit w m j first last step
  obtain ⟨sub, absentEdge, bd, forest, sz⟩ := cert i hi
  rw [eq, power] at sz
  obtain ⟨path, cycle⟩ := decode V G a b (S i) hab sub bd forest
  cases p with
  | false =>
    obtain ⟨c, hc, len⟩ := cycle (chord rfl) (absentEdge rfl)
    exact Or.inl ⟨k, a, c, hk, hc, len.trans sz⟩
  | true =>
    obtain ⟨rfl, rfl⟩ := terms rfl
    obtain ⟨q, hq, len⟩ := path
    exact Or.inr ⟨k, q, hk, hq, by simpa [len, Nat.add_comm] using sz⟩

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R2
