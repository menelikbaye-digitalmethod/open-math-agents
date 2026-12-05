import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1

/-! Suppressing a degree-two root records exact terminal path lengths on a marked
edge of a smaller cubic graph. A rooted triangle has two possible traversals. -/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R3
open SimpleGraph
open scoped Classical

/-- Compress the root or the triangle containing it. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected → ∀ r : V, G.degree r = 2 → (∀ v, v ≠ r → G.degree v = 3) →
    (∀ ⦃u v⦄, G.Adj u v → ¬ G.IsBridge s(u,v)) →
    (∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) ∨
    ∃ (n : ℕ) (_ : n < Fintype.card V) (H : SimpleGraph (Fin n))
      (_ : DecidableRel H.Adj) (u v : Fin n) (_ : H.Adj u v),
      H.Connected ∧ (∀ w, H.degree w = 3) ∧
      (∀ ⦃x y⦄, H.Adj x y → ¬ H.IsBridge s(x,y)) ∧
      let J := H.deleteEdges {s(u,v)}
      (¬ ∃ (k : ℕ) (x : Fin n) (c : J.Walk x x), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) ∧
      ((∀ p : J.Walk u v, p.IsPath → ∃ c : G.Walk r r, c.IsCycle ∧ c.length = p.length + 2) ∨
       (∀ p : J.Walk u v, p.IsPath → ∀ j : ℕ, (j = 3 ∨ j = 4) →
         ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length = p.length + j))

/-- Both expansions of the same marked cubic edge must be served. -/
def H2 : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (u v : Fin n),
    H.Adj u v → H.Connected → (∀ w, H.degree w = 3) →
    (∀ ⦃x y⦄, H.Adj x y → ¬ H.IsBridge s(x,y)) →
    let J := H.deleteEdges {s(u,v)}
    (¬ ∃ (k : ℕ) (x : Fin n) (c : J.Walk x x), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) →
    (∃ (k : ℕ) (p : J.Walk u v), 2 ≤ k ∧ p.IsPath ∧ p.length + 2 = 2 ^ k) ∧
    (∃ (k j : ℕ) (p : J.Walk u v), 2 ≤ k ∧ p.IsPath ∧ (j = 3 ∨ j = 4) ∧ p.length + j = 2 ^ k)

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1.H2 := by
  intro compress paths V G fin adj conn r dr deg br
  classical
  rcases compress V G conn r dr deg br with done | h
  · exact done
  obtain ⟨n, _, H, dec, u, v, e, hc, hd, hb, avoid, lift⟩ := h
  obtain ⟨one, two⟩ := @paths n H dec u v e hc hd hb avoid
  rcases lift with l | l
  · obtain ⟨k, p, hk, hp, eq⟩ := one
    obtain ⟨c, hcy, he⟩ := l p hp
    exact ⟨k, r, c, hk, hcy, he.trans eq⟩
  · obtain ⟨k, j, p, hk, hp, hj, eq⟩ := two
    obtain ⟨x, c, hcy, he⟩ := l p hp j hj
    exact ⟨k, x, c, hk, hcy, he.trans eq⟩
end OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R3
