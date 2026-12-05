import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R2

-- Credit: @dimitrismoustakas

/-!
# A spanning tour for a finite connected graph

Start with the stationary walk at one vertex. While a vertex is still missing,
connectedness gives an edge from a visited vertex to an unvisited one. Rotate the
closed walk to that edge and insert an outward step and a return step. Each new
vertex adds exactly two steps, giving a tour of length 2(n − 1) for n ≥ 2.
-/


open MeynielConjecture SimpleGraph

/-- Each new vertex costs one outward step and one return step. Rotating the old closed walk
to the attachment vertex preserves its length and all previously visited vertices. -/
lemma partial_tour {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) :
    ∀ k : ℕ, k < Fintype.card V →
      ∃ (s : Finset V) (x : V) (p : G.Walk x x),
        s.card = k + 1 ∧ x ∈ s ∧ p.length = 2 * k ∧ ∀ v ∈ s, v ∈ p.support := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨x⟩ := hG.nonempty
    refine ⟨{x}, x, .nil, by simp, by simp, by simp, ?_⟩
    intro v hv
    simpa using hv
  | succ k ih =>
    intro hk
    obtain ⟨s, x, p, hs, hx, hp, covers⟩ := ih (by omega)
    have missing : ∃ y : V, y ∉ s := by
      by_contra! hall
      rw [Finset.eq_univ_of_forall hall, Finset.card_univ] at hs
      omega
    obtain ⟨y, hy⟩ := missing
    obtain ⟨path⟩ := hG.preconnected x y
    obtain ⟨⟨⟨a, b⟩, e⟩, _, ha, hb⟩ := path.exists_boundary_dart (s : Set V) hx hy
    let q := p.rotate a (covers a ha)
    refine ⟨insert b s, a, .cons e (.cons e.symm q), ?_, Finset.mem_insert_of_mem ha, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hb, hs]
    · simp only [Walk.length_cons, q, Walk.length_rotate, hp]
      omega
    · intro v hv
      rcases Finset.mem_insert.mp hv with h | h
      · subst v
        simp [Walk.support_cons]
      · simp only [Walk.support_cons, List.mem_cons]
        exact Or.inr (Or.inr ((p.mem_support_rotate_iff a _).2 (covers v h)))

/-- For an order of at least two the cyclic list has exactly twice the number of vertices
minus two entries. A singleton uses two stationary entries. -/
theorem short_tour {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) :
    ∃ w : Fin (2 * (Fintype.card V - 2) + 2) → V,
      Function.Surjective w ∧ ∀ i, Step G (w i) (w (i + 1)) := by
  classical
  have : Nonempty V := hG.nonempty
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  obtain ⟨s, x, p, hs, _, hp, covers⟩ :=
    partial_tour G hG (Fintype.card V - 1) (by omega)
  have hall : s = Finset.univ := Finset.eq_univ_of_card s (by omega)
  let m := 2 * (Fintype.card V - 2)
  have hlen : p.length ≤ m + 2 := by dsimp [m]; omega
  refine ⟨fun i : Fin (m + 2) => p.getVert i.val, ?_, ?_⟩
  · intro v
    have hv := covers v (by simp [hall])
    obtain ⟨j, hj, hjlen⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    by_cases h : j < m + 2
    · exact ⟨⟨j, h⟩, hj⟩
    · exact ⟨0, p.getVert_zero.trans ((p.getVert_of_length_le (by omega)).symm.trans hj)⟩
  · intro i
    change Step G (p.getVert i.val) (p.getVert (i + 1).val)
    have next (j : ℕ) : Step G (p.getVert j) (p.getVert (j+1)) := by
      by_cases h : j < p.length
      · exact Or.inr (p.adj_getVert_succ h)
      · exact Or.inl ((p.getVert_of_length_le (by omega)).trans (p.getVert_of_length_le (by omega)).symm)
    rw [Fin.val_add_one]
    split
    · rename_i last
      subst i
      simpa only [Fin.val_last, Walk.getVert_zero, p.getVert_of_length_le hlen] using next (m+1)
    · exact next _

theorem OMA.solution : OMA.R_MeynielConjecture_meyniel_conjecture_R2.H1 := fun _ _ => short_tour
