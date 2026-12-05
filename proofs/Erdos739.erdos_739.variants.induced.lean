import FormalConjectures.ErdosProblems.«739»

/-!
Shift graph argument for Galvin's theorem, following and simplifying the earlier proof credited to @senamakel.

Reused from that proof: the overall strategy (finite/infinite split on `μ`; apply the hypothesis to a shift
graph of large chromatic number, get an induced subgraph of chromatic number `μ`, and recolour it with `κ * 2`
colours, using `2 ^ μ ≤ 2 ^ κ`); the sets `g x` of colours used at pairs starting in `x`, with the colour of `q`
in `g q.1` but not in `g q.2`; their use both as an injection on points (lower bound) and for recolouring the
induced subgraph; attaining the chromatic cardinal via `csInf_mem`; and the final cardinal comparison.

New here: the vertices are all ordered pairs of distinct points of `Set (Set κ.out)`, so no linear order or
separate `κ` case is needed; one statement `A` about pullbacks of the graph, valid for both the whole graph and
the induced subgraph, puts the sets `g x` inside `κ.out`, so Cantor's theorem gives the lower bound; and a pair is
coloured by a separating point of `κ.out` with its truth value in `g q.1`, which replaces the antichain encoding.
-/

open Cardinal

theorem OMA.solution : type_of% @Erdos739.erdos_739.variants.induced := by
  intro H κ μ l
  obtain u | u := lt_or_ge μ ℵ₀
  · lift κ to ℕ using l.trans u
    lift μ to ℕ using u
    norm_cast at *
    gcongr
    simp
  by_contra! n
  let G : SimpleGraph {p : Set (Set κ.out) × _ // p.1 ≠ p.2} := .fromRel (·.1.2 = ·.1.1)
  have A W f (l : (G.comap f).chromaticCardinal ≤ μ) :
      ∃ g : _ → Set κ.out, ∀ w : W, g (f w).1.1 ≠ g (f w).1.2 := by
    have ⟨C, e, ⟨c⟩⟩ := (csInf_mem ⟨_, W, rfl, ⟨.mk id (·.ne)⟩⟩ : (G.comap f).chromaticCardinal ∈ _)
    have ⟨i⟩ : #(Set C) ≤ #(Set κ.out) := by
      simpa using (power_le_power_left two_ne_zero (e.trans_le l)).trans n
    exact ⟨fun x ↦ i (c '' {q | x = (f q).1.1}), fun w h ↦
      have ⟨q, a, b⟩ := (i.2 h).subset ⟨w, rfl, rfl⟩
      c.valid ⟨by grind, .inl a⟩ b.symm⟩
  have ⟨s, t⟩ := H _ G μ u (not_le.1 fun h ↦
    have ⟨g, p⟩ := A _ id h
    Function.cantor_injective g fun x y e ↦ by_contra (p ⟨(x, y), ·⟩ e))
  have ⟨g, p⟩ := A s (·) t.le
  choose k m using fun w ↦ not_forall.1 (mt Set.ext (p w))
  exact (t.ge.trans (csInf_le' ⟨κ.out × Prop, rfl, ⟨.mk (fun w ↦ (k w, k w ∈ g w.1.1.1)) fun {w v} h e ↦
    have ⟨a, b⟩ := Prod.mk.inj e
    h.2.elim (fun h ↦ m w (h ▸ a ▸ b.to_iff)) fun h ↦ m v (h ▸ a ▸ b.symm.to_iff)⟩⟩)).not_gt
    (by simpa [mul_two] using add_lt_of_lt u l l)
